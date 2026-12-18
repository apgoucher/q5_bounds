import Q5Bounds.Q5.Lower.Frontend.CodeRowMPReachCross

/-! # Inductive arithmetic for a finite congruence table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open MP.Witness.Reach (Base)
open MP.Witness.Reach.Pure
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open AddSeed (Pf pad get ap extra)
open Values (fit room carry)
open Source.Forcing.Arithmetic (prodF)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {p q : HF.Formula n}
    {D B M T l i j x y z a b r s u v w k : Fin n}

/-- M is divisible by all the positive integers through l. -/
def Common (l M : Fin n) :=
  HF.Formula.all (.imp (number 0) (.imp (.mem 0 l.succ)
    (.all (.imp (successor 1 0) (Div 0 M.succ.succ)))))

theorem Common.map (f : Fin n → Fin m) :
    rename f (Common l M) = Common (f l) (f M) := by
  simp only [Common,rename,Line.rename_number,divRename]
  rfl

theorem Common.size (l M : Fin n) : depth (Common l M) ≤ 220 := by
  have h := divSizeSmall 0 M.succ.succ
  simp only [Common,depth,AddAdvance.succDepth,AddAdvance.numDepth]
  omega

theorem Common.hit (h : Pf Γ (Common l M) d) (ni : Pf Γ (number i) 512)
    (il : Pf Γ (.mem i l) 0) (succ : Pf Γ (successor i s) 0) :
    Pf Γ (Div s M) (max d 512 + 16) := by
  have y := (h.allE i).enlarge (max_le le_rfl (fit ((Common.size l M).trans (by decide)))) le_rfl
  simp only [rename,Line.rename_number,divRename] at y
  let U := HF.Formula.all (.imp (successor i.succ 0) (Div 0 M.succ))
  have x : Pf Γ U (max d 512 + 4) := pad (ap (ap y ni) il) (by omega)
  have c : price U ≤ AddSeed.K := by
    have := divSizeSmall 0 M.succ
    apply fit
    simp only [U,depth,AddAdvance.succDepth]
    omega
  have w := (x.allE s).enlarge (max_le le_rfl c) le_rfl
  simp only [rename,divRename] at w
  exact pad (ap w succ) (by omega)

theorem Common.intro (l M : Fin n)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ i s, Pf Δ (number i) 0 → Pf Δ (.mem i (g l)) 0 →
        Pf Δ (successor i s) 0 → Pf Δ (Div s (g M)) d) : Pf Γ (Common l M) (d+32) := by
  let N := number (0 : Fin (n+1))
  let J := HF.Formula.mem 0 l.succ
  let S := successor (1 : Fin (n+2)) 0
  let e := Force.comp (Force.comp (Values.bind Γ N)
    (Force.addContext (N :: Γ.map (rename Fin.succ)) J))
    (Values.bind _ S)
  have a : Pf (J::N::Γ.map (rename Fin.succ)) N 0 := get (.tail _ List.mem_cons_self)
  have b : Pf (J::N::Γ.map (rename Fin.succ)) J 0 := get List.mem_cons_self
  have y := body e 1 0 (Values.num (Values.bind _ S) a) (carry (Values.bind _ S) b)
    (get List.mem_cons_self)
  apply y.impI.allI.impI.impI.allI.enlarge _ (by omega)
  have := divSizeSmall 0 M.succ.succ
  simp only [N,J,S,price,depth,AddAdvance.succDepth,AddAdvance.numDepth,AddSeed.K,
    GroundMatrix.Terms.Addition.cap,Function.comp_apply,id_eq]
  omega

/-- Multiplication cannot erase a bit that was already set. -/
theorem push (A : Base Γ) (p : Pf Γ (Div D v) 0) (t : Pf Γ (prodF B v w) 0) :
    Pf Γ (Div D w) (2^228) := by
  refine pad (divOpen (e:=2^227+512) p ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m Δ f k x nx dx
  rw [divRename]
  have F := A.map k
  have t' := Unpair.prodMap k t
  have z := F.facts.data.mulAt (MP.Ring.input t') (pad nx (by decide))
  refine pad (Values.pick (e:=2^227+48) Values.mulSize z
    ((divSizeSmall ..).trans (by decide)) ?_) (by decide)
  intro m' Δ' g h q nq prod
  rw [divRename]
  exact pad (divIntro (pad nq (by decide))
    (rotate (F.map h) (Unpair.prodMap h dx) (Unpair.prodMap h t') prod)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Finite
end
