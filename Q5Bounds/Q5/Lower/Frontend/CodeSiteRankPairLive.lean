import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairRows

/-! # The doubleton name satisfies the hereditary entry test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open private Family.compareAtPair from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
open private PairRows.retag from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankPairRows
local notation "op" => VonNeumannArithmetic.ordered
namespace PairRows

private theorem clean (E : Order.EqEnv Γ) (w : Site n)
    (m : Pf Γ (named w x) 0) (e : Pf Γ (empty c) 0)
    (l : Pf Γ (op x c a) 0) (o : Pf Γ (op u v t) 24) (eq : Pf Γ (.eq t a) 0) :
    Pf Γ (Family.entryClauses w.carrier w.names u v) 1184 := by
  let P := op u v a
  have k := Family.compareAtPair (y:=u) (c:=v) (t:=a) (E.push P) w.carrier
    (pad (Order.extra P m) (by decide)) (pad (Order.extra P e) (by decide))
    (pad (Order.extra P l) (by decide)) (get List.mem_cons_self)
  exact k.inlineProof (PairRows.retag E o eq)

private theorem observed (E : Order.EqEnv Γ) (h : PairRows Γ x y z)
    (l : Pf Γ (named w x) 0) (r : Pf Γ (named w y) 0)
    (o : Pf Γ (op u v t) 24) (m : Pf Γ (.mem t z) 24) :
    Pf Γ (Family.entryClauses w.carrier w.names u v) 1204 := by
  obtain ⟨c,a,b,e,i,j,k⟩ := h
  have j₁ := Hit.mk (Order.doubletonOut k m) (of_decide_eq_true rfl)
  exact Graph.casesOr j₁ (of_decide_eq_true rfl)
    (clean (E.push _) w (Order.extra _ l) (Order.extra _ e) (Order.extra _ i)
      (Order.extra _ o) (get List.mem_cons_self))
    (clean (E.push _) w (Order.extra _ r) (Order.extra _ e) (Order.extra _ j)
      (Order.extra _ o) (get List.mem_cons_self))

theorem rows (h : PairRows Γ x y z) (E : Order.EqEnv Γ)
    (l : Pf Γ (named w x) 0) (r : Pf Γ (named w y) 0) : Live.Rows Γ w z := by
  intro m Δ f i u v j
  let P := andF (op u.succ v.succ 0) (.mem 0 (f z).succ)
  have k := comp i (Order.added P Δ)
  have e := Hit.mk j ((Graph.entDepth ..).trans (by decide))
  have q := observed (u:=u.succ) (v:=v.succ) (t:=0) (w:=w.map (Fin.succ ∘ f))
    (E.map k) (h.map k) (carry k l) (carry k r) e.opened.left.pf e.opened.right.pf
  exact pad (e.elim (p:=Family.entryClauses (f w.carrier) (f w.names) u v) (e:=1204)
    (done q) (of_decide_eq_true rfl)) (by decide)

theorem eligible (h : PairRows Γ x y z) (k : Family.Laws Γ)
    (a : FamilySite.Data Γ w W κ L b M)
    (l : Pf Γ (named w x) (57+2^120)) (r : Pf Γ (named w y) (57+2^120))
    (low : Pf Γ (.mem z L) (2^224)) : Inside Γ w L z (2^225) := by
  refine ⟨pad low (by decide),?_⟩
  let P := named w x
  let Q := named w y
  let R := HF.Formula.mem z L
  let Θ := R :: Q :: P :: Γ
  have i : Force.extend id Γ Θ := Atoms.EqLogic.keep fun _ j => .tail _ (.tail _ (.tail _ j))
  have A := a.map i
  have m := CheckRank.memberIn (y:=z) (e:=0) A.low A.high A.rise (get List.mem_cons_self)
  have v := Live.ofRows A (Graph.carryPair i k.pair) (k.unions.map i) ((h.map i).rows
    (w:=w) (k.nums.eq.map i) (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self))) (pad m (by decide))
  exact pad (((v.inlineProof (Order.extra Q (Order.extra P low))).inlineProof
    (Order.extra P r)).inlineProof l) (by decide)

end PairRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
