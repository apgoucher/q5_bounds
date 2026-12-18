import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveNumeric
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged

/-! # A singleton numerical environment

An internal index below one is equal to zero. The equality transports
the entire package, including its witnesses and numerical address.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Strong (Pf K fit pad carry ap get extra)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Fits done)
open Row.Rejection.Probe.Logic.Special.Alignment (index indexMap indexSize Address)
open Row.Rejection.Term (tripleMap)
open private Line.rename_number Line.rename_comp Line.rename_and Line.rename_pair
  Line.rename_ex Line.rename_plus Line.rename_num
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {good : HF.Formula 1}
  {T σ N r a b i j u x y z p h w o : Fin n}

open Row.Unary.Alignment (takeBoth)

theorem assignedAtIntro (sg : depth good ≤ 1000)
    (nu : Pf Γ (number u) d) (nj : Pf Γ (number j) d) (add : Pf Γ (plus i r j) d)
    (tx : Pf Γ (tagged 0 x i) d) (val : Pf Γ (tripleF T x σ u) d)
    (ty : Pf Γ (tagged 0 y j) d) (ok : Pf Γ (CanHit good 0 y a u) d) :
    Pf Γ (assignedAt good T σ r a i) (d+220) := by
  have row : Fits Γ (assignRow good T σ r a i u x y j) (d+160) := by
    exact ((done nu).and ((done nj).and ((done add).and ((done tx).and
      ((done val).and ((done ty).and (done ok))))))).pad (by omega)
  have proof : Fits Γ (assignedAt good T σ r a i) (d+208) := by
    unfold assignedAt
    apply Fits.some u
    simp only [Line.rename_ex,assignRowMap]
    apply Fits.some x
    simp only [Line.rename_ex,assignRowMap]
    apply Fits.some y
    simp only [Line.rename_ex,assignRowMap]
    apply Fits.some j
    rw [assignRowMap]
    exact row
  exact pad (proof ((assignedAtSize sg ..).trans (by decide))) (by omega)

theorem belowOne (A : Base Γ) (zero : Pf Γ (empty z) 0)
    (one : Pf Γ (numeralF o 1) 0) (lt : Pf Γ (.mem i o) 0) :
    Pf Γ (.eq i z) 1024 := by
  rw [numeralF,numeralF] at one
  refine pad (takeBoth (d:=800) one (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_)
    (by decide)
  intro Θ ext e s
  have r := (AddAdvance.successorTest (a:=0) (b:=o.succ) s.arithmetic i.succ).1
  have j : AddSeed.Pf Θ (orF (.mem i.succ 0) (.eq i.succ 0)) 283 :=
    AddSeed.ap r (Deriv.arithmetic (e:=0) (carry ext lt))
  have no : Pf Θ ((HF.Formula.mem i.succ 0).imp .bot) 2 :=
    (e.allE i.succ).enlarge (of_decide_eq_true rfl) le_rfl
  have g := A.map ext
  have q := g.facts.data.basis.env.emptyEq (x:=0) (y:=z.succ)
    e.arithmetic (carry ext zero).arithmetic
  have h : Pf Θ (.eq i.succ 0) 284 :=
    ap (j.enlarge (show AddSeed.K ≤ K by decide) le_rfl) no
  exact pad (Order.AtRank.trans (by decide) g.eq h (q.enlarge (by decide) le_rfl)) (by decide)

theorem assignedAtChange (sg : depth good ≤ 1000) (A : Base Γ)
    (fz : Pf Γ (.eq i z) 1024) (atZ : Pf Γ (assignedAt good T σ r a z) d) :
    Pf Γ (assignedAt good T σ r a i) (max d 16000+1) := by
  have agreement : Order.AtRank.Agree K Γ (atSlot z) (atSlot i) 1029 := by
    refine Fin.cases ?_ ?_
    · exact ⟨Order.AtRank.symm (by decide) A.eq fz,pad fz (by decide)⟩
    intro j
    have v := Order.AtRank.refl (k:=K) (by decide) A.eq j
    exact ⟨pad v (by decide),pad v (by decide)⟩
  have sm := assignedAtSize sg T.succ σ.succ r.succ a.succ 0
  have flow := Order.AtRank.congr A.eq (assignedAt good T.succ σ.succ r.succ a.succ 0)
    (by unfold K; omega) _ _ agreement (by decide)
  rw [assignedAtMap,assignedAtMap] at flow
  exact pad (ap flow atZ) (by omega)

theorem assignedOne (sg : depth good ≤ 1000) (A : Base Γ)
    (zero : Pf Γ (empty z) 0) (one : Pf Γ (numeralF o 1) 0)
    (atZ : Pf Γ (assignedAt good T σ r a z) d) :
    Pf Γ (Assigned good T σ o r a) (max d 16000+7) := by
  let P := HF.Formula.mem 0 o.succ
  have l := Strong.bind Γ P
  have e := belowOne (i:=0) (z:=z.succ) (A.map l) (carry l zero)
    (Row.MP.Tag.mapLit l one) (get List.mem_cons_self)
  have u := carry l atZ
  rw [assignedAtMap] at u
  have value := assignedAtChange sg (A.map l) e u
  have proof : Fits Γ (Assigned good T σ o r a) (max d 16000+7) :=
    (done value).imp.all
  exact proof ((assignedSize sg ..).trans (by decide))

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
