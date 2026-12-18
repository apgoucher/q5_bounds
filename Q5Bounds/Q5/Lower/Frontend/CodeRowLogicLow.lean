import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedTreeCheck

/-! # The tag guard for a logical axiom

Construct the numeral at the top of the finite tag interval by
successor steps from the actual tag. This supplies its number proof,
literal graph and strict inequality together, with no input for 27.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic.Test (numeralF)
open AddSeed (Pf get extra ap pad)
open SetArithmetic (rename)
open Values (fit room carry)
open GraphKit (depth depth_and depth_ex depth_rename)
open MP.Witness.Reach (Base)
open Calc (Tree)
open Trail.Loaded (loaded)
open private Line.rename_ex Line.rename_and Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private AddSeed.orLeft from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedBase
variable {n m j r : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M i h k v y : Fin n}

private def high (k : Fin n) (r : Nat) :=
  ex (andF (numeralF 0 r) (.mem k.succ 0))

private theorem highSize (k : Fin n) (hr : r ≤ 31) : depth (high k r) ≤ 500 := by
  have a := literalSizeAll (0 : Fin (n+1)) r
  rw [high,depth_ex,depth_and,depth]
  omega

private theorem highMap (f : Fin n → Fin m) (k : Fin n) (r : Nat) :
    rename f (high k r) = high (f k) r := by
  rw [high,Line.rename_ex,Line.rename_and,Line.rename_num]
  rfl

private theorem advance (A : Base Γ) (hr : r < 31)
    (u : Pf Γ (numeralF y r) 24) (old : k = y ∨ Pf Γ (.mem k y) 24) :
    Pf Γ (high k (r+1)) 26000 := by
  let Y := number y
  have j := Force.addContext Γ Y
  have out : Pf (Y :: Γ) (high k (r+1)) 1048 := by
    refine Values.pickSucc (x:=y) (e:=1000) (A.map j).facts.data (get List.mem_cons_self)
      ((highSize k (by omega)).trans (by decide)) ?_
    intro m Δ f e z _ s
    rw [highMap]
    have b := Force.comp j e
    have g := carry b u
    rw [Line.rename_num] at g
    have mem : Pf Δ (.mem (f k) z) 512 := by
      rcases old with rfl|old
      · exact AddAdvance.selfMember (A.map b).facts.data.basis.env (pad s (by decide))
      have h : Pf Δ (.mem (f k) (f y)) 24 := carry b old
      exact pad (ap (AddAdvance.successorTest (pad s (by decide)) _).2
        (AddSeed.orLeft h (of_decide_eq_true rfl) (of_decide_eq_true rfl))) (by decide)
    have lit : Build Δ (numeralF z (r+1)) AddSeed.K 60 := by
      rw [numeralF]
      apply Build.one (d:=48) (f y)
      rw [Line.rename_and,Line.rename_num]
      exact (DecoderArithmetic.done g).and (DecoderArithmetic.done s)
    have c : Build Δ (high (f k) (r+1)) AddSeed.K 548 := by
      apply Build.one (d:=536) z
      rw [Line.rename_and,Line.rename_num]
      exact lit.and (DecoderArithmetic.done mem)
    exact pad (c (fit ((highSize _ (by omega)).trans (by decide)))) (by decide)
  exact pad (out.inlineProof (literalNumber A.facts (by omega) u)) (by omega)

private theorem highAt (A : Base Γ) (hj : j < r) (hr : r ≤ 31)
    (tag : Pf Γ (numeralF k j) 0) : Pf Γ (high k r) (27000*r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases e : j = r
    · subst j
      exact pad (advance A (by omega) (pad tag (by decide)) (.inl rfl)) (by omega)
    let P := andF (numeralF 0 r) (.mem k.succ 0)
    have m : Pf (P :: Γ.map (rename Fin.succ)) P 0 := get List.mem_cons_self
    have sm := highSize k (show r ≤ 31 by omega)
    rw [high,depth_ex] at sm
    have g : price P ≤ AddSeed.K := fit (by unfold P; omega)
    have out := advance (A.map (Values.bind Γ P)) (by omega) (m.left g) (.inr (m.right g))
    have w : Pf (P :: Γ.map (rename Fin.succ)) (rename Fin.succ (high k (r+1))) 26000 := by
      rw [highMap]
      exact out
    exact pad ((ih (by omega) (by omega)).exE w
      (room ((highSize _ (by omega)).trans (by decide)))
      (room ((highSize _ (by omega)).trans (by decide)))) (by omega)

theorem logicLow (A : Base Γ) (nk : Pf Γ (number k) 0) {j : Nat}
    (hj : j < 27) (tag : Strong.Pf Γ (numeralF k j) 0) :
    Trail.Fits Γ (bad (.lt (.var 7) (.lit 27)) L Z X l D M i h k v) (2^232) := by
  intro sm
  let W := numeralF k j
  have high27 : Strong.Pf Γ (high k 27) (27000*27) := by
    have t := highAt (k:=k) (A.map (Force.addContext Γ W)) hj (by decide)
      (get List.mem_cons_self)
    exact (t.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl).inlineProof tag
  let P := andF (numeralF 0 27) (.mem k.succ 0)
  let Δ := P :: Γ.map (rename Fin.succ)
  have m : Pf Δ P 0 := get List.mem_cons_self
  have g : price P ≤ AddSeed.K := fit (by
    have h := highSize k (by decide : 27 ≤ 31)
    rw [high,depth_ex] at h
    unfold P
    omega)
  have u := Values.bind Γ P
  let Q := number (0 : Fin (n+1))
  have c := Force.addContext Δ Q
  let f := pack v.succ k.succ h.succ i.succ M.succ D.succ l.succ L.succ Z.succ X.succ
  have left : Tree (Q :: Δ) loaded.slots f loaded.reg (.var 7) k.succ 0 :=
    .reg ⟨.there .here,rfl,rfl⟩ (extra Q (pad (Values.num u nk) (by decide)))
  have right : Tree (Q :: Δ) loaded.slots f loaded.reg (.lit 27) 0 0 :=
    .lit (get List.mem_cons_self) (by decide) (extra Q (m.left g))
  let T := bad (.lt (.var 7) (.lit 27)) L Z X l D M i h k v
  have seen : Strong.Pf (Q :: Δ) (rename Fin.succ T) (2^230) := by
    have st : depth (rename Fin.succ T) ≤ 2^245 := by rw [depth_rename]; exact sm
    unfold T at st ⊢
    rw [badMap] at st ⊢
    exact Tree.checkLess (t:=loaded) (A.map (Force.comp u c)) left right
      (extra Q (pad (m.right g) (by decide))) (by decide) (by decide) st
  have num := literalNumber (A.map u).facts (by decide : 27 ≤ 31) (m.left g)
  have b := seen.inlineProof (num.enlarge (show AddSeed.K ≤ Strong.K by decide) le_rfl)
  exact Strong.pad (high27.exE (p:=P) (q:=T) b
    (Strong.room ((highSize _ (by decide : 27 ≤ 31)).trans (by decide)))
    (by unfold price Strong.K; unfold T; omega)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
