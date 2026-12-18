import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflBase

/-! # Distinguishing equality from membership in the atomic diagram

The actual equality code is a pair with tag three. A candidate
membership parse would assign tag two to the same pair. A candidate
equality parse has the same two operand addresses, by two applications
of pair cancellation.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open MatrixEval.RejectPath (Pattern)
open Strong (Pf pad fit get carry extra ap)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open Recognize (site)
open Children (up bindSlots)
open DecoderArithmetic (Build done)
open MP (Move sat satDepth)
open MP.Tag (mapPair mapLit openCode cancel)
open MP.Tag.Shell (injective)
open private MP.parts from Q5Bounds.Q5.Lower.Frontend.CodeRowMPInversion
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {X Y Z W a t r x y i j k u v U T D σ : Fin n}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {p q : HF.Formula n}

open private MP.Tag.changeOutput from Q5Bounds.Q5.Lower.Frontend.CodeRowMPTagCases

structure Shape (Γ : List (HF.Formula n)) (U a x y : Fin n) : Prop where
  ctx : MP.Context Γ U
  code : ∃ t r, Pf Γ (numeralF t 3) 0 ∧ Pf Γ (pairF t r a) 0 ∧ Pf Γ (pairF x y r) 0

theorem Shape.map (A : Shape Γ U a x y) (h : Force.extend g Γ Δ) :
    Shape Δ (g U) (g a) (g x) (g y) := by
  obtain ⟨t,r,num,outer,inner⟩ := A.code
  exact ⟨A.ctx.map h,g t,g r,mapLit h num,mapPair h outer,mapPair h inner⟩

theorem Shape.fresh (A : Shape Γ U a x y) :
    Shape (Γ.map (rename Fin.succ)) U.succ a.succ x.succ y.succ :=
  A.map (g:=Fin.succ) (fun _ h => List.mem_map_of_mem h)

theorem Shape.label (A : Shape Γ U a x y) : Gate.Label Γ U a 3 := by
  obtain ⟨_,_,num,outer,_⟩ := A.code
  exact Gate.Label.ofPair A.ctx (pad num (by decide)) (pad outer (by decide)) (by decide)

theorem Shape.identify (A : Shape Γ U a x y)
    (h : Pf Γ (MP.Tag.binary 3 a i j) d) (hd : d ≤ 512) :
    Pf Γ (.eq i x) (2^225) ∧ Pf Γ (.eq j y) (2^225) := by
  obtain ⟨_,_,_,outer,inner⟩ := A.code
  have both : Pf Γ (andF (.eq i x) (.eq j y)) (2^225-32) := by
    refine pad (openCode (e:=2^224+5000) (p:=andF (.eq i x) (.eq j y)) (by decide)
      h (of_decide_eq_true rfl) ?_) (by omega)
    intro m Δ f b _ _ _ ov iv
    have C := A.ctx.map b
    have eq := (cancel injective C ov (mapPair b outer)).2
    have w := MP.Tag.changeOutput C eq iv
    obtain ⟨left,right⟩ := cancel injective C w (mapPair b inner)
    rw [Line.rename_and,rename,rename]
    exact pad (left.andI right (of_decide_eq_true rfl)) (by decide)
  exact ⟨pad (both.left (of_decide_eq_true rfl)) (by decide),
    pad (both.right (of_decide_eq_true rfl)) (by decide)⟩

private theorem rejectInner (A : Gate.Label Γ U a 3) :
    Move Γ (andF p (andF q (MP.Tag.binary 2 a i j))) .bot (2^225+12) := by
  intro s t
  apply Move.reject _ s t
  let P := andF p (andF q (MP.Tag.binary 2 a i j))
  obtain ⟨_,w,_,sm⟩ := MP.parts (get (Γ:=P::Γ) (d:=0) List.mem_cons_self) s
  have r := (MP.parts w sm).2.1
  rw [← MP.Tag.binaryEq a] at r
  exact (A.map (Force.addContext _ _)).binary (D:=a) (x:=i) (y:=j)
    2 (by decide) (by decide) (pad r (by decide))

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.binaryAt
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms

theorem rejectMembership (A : Gate.Label Γ U a 3) :
    Move Γ (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.membershipAt a i j) .bot
      (2^225+12+54+54) :=
  Move.eliminate (Move.eliminate (rejectInner A.fresh.fresh))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Equal
end
