import Q5Bounds.Q5.Lower.Frontend.CodeJointLiveClean
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyCheckSecond
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound

/-! # The name for the small universe

Select the empty-condition tags in Vκ whose first coordinates are live
names at b. In particular every live name in Vκ contributes its tag.
The result is itself a live name at b, by the hereditary row check.
-/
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

open private Family.readTag from Q5Bounds.Q5.Lower.Frontend.CodeFamilyCleanTag
open private Family.tagSubset from Q5Bounds.Q5.Lower.Frontend.CodeFamilyLiveBound
open CheckSeparation (tagged taggedDepth)

abbrev Law (w : Site n) (L U : Fin n) := describe .tags L w.names w.names U

private theorem observed (E : Order.EqEnv Γ) (a : Pf Γ (Law w L U) 0)
    (o : Pf Γ (VonNeumannArithmetic.ordered y c p) 24) (mem : Pf Γ (.mem p U) 24) :
    Pf Γ (Family.entryClauses w.carrier w.names y c) 768 := by
  let P := andF (HF.Formula.mem 0 w.names.succ) (Graph.tag 0 p.succ)
  have i := Order.added P Γ
  have h : Pf Γ (tagged w.names p) 51 := takeTest a mem
  have q := Hit.mk h ((taggedDepth ..).le.trans (by decide))
  have t := carry i o
  rw [Graph.orderedEq] at t
  have z := Family.readTag (E.map i) w.carrier.succ (pad q.opened.left.pf (by decide))
    q.opened.right.pf t
  exact q.elim (e:=720) (done z) (of_decide_eq_true rfl)

theorem rows (E : Order.EqEnv Γ) (a : Pf Γ (Law w L U) 0) : Live.Rows Γ w U := by
  intro m Δ f i y c h
  let P := andF (VonNeumannArithmetic.ordered y.succ c.succ 0) (.mem 0 (f U).succ)
  have j := Order.added P Δ
  have q := Hit.mk h ((Graph.entDepth ..).trans (by decide))
  have z := observed (w:=(w.map f).map Fin.succ) (L:=(f L).succ) (U:=(f U).succ)
    (y:=y.succ) (c:=c.succ) (p:=0) (E.map (comp i j))
    (carryDescription (f:=Fin.succ ∘ f) (comp i j) a) q.opened.left.pf q.opened.right.pf
  exact pad (q.elim (p:=Family.entryClauses (f w.carrier) (f w.names) y c) (e:=768)
    (done z) (of_decide_eq_true rfl)) (by decide)

theorem eligible (a : FamilySite.Data Γ w W κ L b M) (k : Family.Laws Γ)
    (t : Pf Γ (Law w L U) 0) : Pf Γ (named w U) (2^142) :=
  Live.ofRows a k.pair k.unions (rows k.nums.eq t)
    (pad (CheckRank.subsetIn a.low a.high a.rise (Family.tagSubset t)) (by decide))

theorem contributes (a : FamilySite.Data Γ w W κ L b M)
    (t : Pf Γ (Law w L U) 0) (l : Pf Γ (.mem y L) 24) (s : Pf Γ (named w y) 85) :
    Pf Γ (Graph.contributes y U) (2^120+223) :=
  Family.allTags a.low t l s

theorem choose (a : FamilySite.Data Γ w W κ L b M) (k : Family.Laws Γ)
    (law : CheckSeparation.Inputs Ω) (closed : Atoms.Equation.Closed Γ Ω)
    (size : price q + 64 ≤ K)
    (next : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ U, Pf Δ (Law (w.map f) (f L) U) 0 →
      Pf Δ (named (w.map f) U) 0 → Pf Δ (rename f q) d) :
    Pf Γ q (max 10 (2^142+d) + 48) := by
  refine useFilter (e:=2^142+d) (law.tagsAt closed L w.names) size ?_
  intro Δ i t
  let N := named (w.map Fin.succ) 0
  have j := Force.addContext Δ N
  have y := eligible (U:=0) (a.map i) (k.map i) t
  exact (next (comp i j) 0 (Order.extra _ t) (get List.mem_cons_self)).inlineProof y

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
