import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSetup
import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachGrowth

/-! # Choose an upper bound on a finite list of search parameters -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

open DecoderArithmetic.Unpair (before)
open MP.Witness.Reach (Base)
variable {x y : Fin n} {Q a b : HF.Formula n}

private theorem casesOr (t : Pf Γ (orF a b) d)
    (l : Pf (a :: Γ) Q e) (r : Pf (b :: Γ) Q e)
    (ha : depth a ≤ 10) (hb : depth b ≤ 10) (hq : depth Q ≤ 2^245) :
    Pf Γ Q (max d e+24) := by
  let s := Q.imp .bot
  have h : Pf (s :: Γ) s 0 := get List.mem_cons_self
  have u : Pf (a :: s :: Γ) Q e := l.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have out := (extra s t).mp (ap (extra a h) u).impI
  have bad := h.mp ((r.impI.weaken (Θ:=s :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [s,price,depth,Strong.K]
    omega
  omega

private theorem weak (a : Pf Γ (.mem x y) 0) : Pf Γ (before x y) 13 := by
  have b := Fits.left (.eq x y) (done a)
  exact b (of_decide_eq_true rfl)

private theorem compare (A : Base Γ) (nx : AddSeed.Pf Γ (number x) 0)
    (ny : AddSeed.Pf Γ (number y) 0) :
    Pf Γ (orF (before x y) (before y x)) 5000 := by
  have t := MP.Witness.Reach.Grow.trichotomy A (AddSeed.pad nx (by decide)) (AddSeed.pad ny (by decide))
  let target := orF (before x y) (before y x)
  have s : depth target ≤ 10 := of_decide_eq_true rfl
  have l : Pf (.mem x y :: Γ) target 26 :=
    Fits.left _ (done (weak (get List.mem_cons_self))) (s.trans (by decide))
  have q : Pf (.eq x y :: Γ) (before x y) 2 :=
    Fits.right _ (done (get (d:=0) List.mem_cons_self)) (of_decide_eq_true rfl)
  have e : Pf (.eq x y :: Γ) target 15 :=
    Fits.left _ (done q) (s.trans (by decide))
  have r : Pf (.mem y x :: Γ) target 15 :=
    Fits.right _ (done (weak (get List.mem_cons_self))) (s.trans (by decide))
  have v := casesOr (get (Γ:=orF (.eq x y) (.mem y x) :: Γ) (d:=0) List.mem_cons_self)
    (extra (orF (.eq x y) (.mem y x)) e |>.weaken (by
      intro u i
      rcases List.mem_cons.mp i with rfl | j
      · exact .tail _ List.mem_cons_self
      rcases List.mem_cons.mp j with rfl | j
      · exact List.mem_cons_self
      exact .tail _ (.tail _ j)))
    (r.weaken (by
      intro u i
      rcases List.mem_cons.mp i with rfl | j
      · exact List.mem_cons_self
      exact .tail _ (.tail _ j)))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (s.trans (by decide))
  exact pad (casesOr (t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    (pad l (show 26 ≤ max 0 15 + 24 by decide)) v
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (s.trans (by decide))) (by decide)

theorem maximum (A : Base Γ) (xs : List (Fin n)) (ny : AddSeed.Pf Γ (number y) 0)
    (nums : ∀ x ∈ xs, AddSeed.Pf Γ (number x) 0)
    (size : depth Q ≤ 2^245)
    (use : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ → ∀ z,
      AddSeed.Pf Δ (number z) 0 →
      (∀ x ∈ xs, AddSeed.Pf Δ (before x z) (2^223 * xs.length + 4)) → Pf Δ Q d) :
    Pf Γ Q (d+6000*xs.length) := by
  induction xs generalizing d with
  | nil =>
    have a := Force.addContext Γ (number y)
    have z := (use a y (AddSeed.extra _ ny) (by simp)).inlineProof
      (ny.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
    exact pad z (by simp)
  | cons x xs ih =>
    refine pad (ih (fun r i => nums r (.tail _ i)) (d:=d+6000) ?_) (by simp only [List.length_cons,Nat.mul_succ]; omega)
    intro Δ j z nz b
    have nx := nums x List.mem_cons_self
    have v : AddSeed.Pf Δ (number x) 0 := DecoderArithmetic.Values.num j nx
    let l := before x z
    let r := before z x
    have L := Force.addContext Δ l
    have R := Force.addContext Δ r
    have left := use (Force.comp j L) z (AddSeed.extra l nz) (by
      intro a i
      rcases List.mem_cons.mp i with rfl | i
      · exact AddSeed.get List.mem_cons_self
      exact AddSeed.pad (AddSeed.extra l (b a i)) (by simp only [List.length_cons,Nat.mul_succ]; omega))
    have right := use (Force.comp j R) x (AddSeed.extra r v) (by
      intro a i
      rcases List.mem_cons.mp i with rfl | i
      · have refl := ((A.map j).facts.data.basis.env.push r).refl a
        exact (AddSeed.extra ((HF.Formula.mem a a).imp .bot) refl).impI.enlarge
          (of_decide_eq_true rfl) (by omega)
      have c := MP.Witness.Reach.Grow.chain ((A.map j).map R)
        (AddSeed.pad (AddSeed.extra r nz) (by decide)) (AddSeed.pad (AddSeed.extra r v) (by decide))
        (AddSeed.extra r (b a i)) (AddSeed.get (d:=0) List.mem_cons_self)
      exact AddSeed.pad c (by simp only [List.length_cons,Nat.mul_succ]; omega))
    exact pad (casesOr (compare (A.map j) v nz) left right
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) size) (by omega)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
