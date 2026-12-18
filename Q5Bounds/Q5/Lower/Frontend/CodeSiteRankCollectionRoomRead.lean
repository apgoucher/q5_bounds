import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionRoomTable

/-! # Decoding a separated atomic row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done iffF sub)
open Force (Pf K T Site get ap pad carry comp)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private GraphKit.Table.testF from Q5Bounds.Q5.Lower.GraphTable
open Greatest.Permutation (pairInj openPair changeFirst)
open Greatest.Permutation.Reverse (pairClosure pairClosureOf)
open Q5Bounds.Choice.SetForcing (atomic)
open Q5Bounds.Choice.SetForcing.Atomic (five mapFive)
open GraphKit.Table (hasF specF specF_depth)
open Measure.Pinned
local notation "op" => VonNeumannArithmetic.ordered
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {φ : HF.Formula 5} {E : Site n}
  {C D L X Y p x y u w : Fin n}

namespace AtomicTable
open Greatest.Permutation (openAt)

private theorem decode {a b c v : Fin n} (s : depth φ ≤ 86) (E : Order.EqEnv Γ)
    (t : Pf Γ (facts φ C D w a b c v) 0) (px : Pf Γ (op p x u) 24)
    (uy : Pf Γ (op u y w) 24) : Pf Γ (lookup φ C D p x y) 18000 := by
  have h := Hit.mk t ((factsSize s ..).trans (by decide))
  unfold facts at h
  obtain ⟨vu,cy⟩ := pairInj E h.right.left.pf uy
  have first : Pf Γ (op a b u) 13000 :=
    pad (changeFirst E (op 1 2 0) (by decide) (two a b) vu h.left.pf) (by decide)
  obtain ⟨ap₁,bx⟩ := pairInj E first px
  have all : ∀ j, Pf Γ (.eq (five a b c C D j) (five p x y C D j)) 14000 :=
    Fin.cases (pad ap₁ (by decide)) (Fin.cases (pad bx (by decide))
      (Fin.cases (pad cy (by decide)) (fun k => pad (E.refl (two C D k)) (by decide))))
  exact pad (ap (E.substitute φ (s.trans (by decide)) _ _ all) h.right.right.pf) (by omega)

private theorem evaluate (s : depth φ ≤ 86) (E : Order.EqEnv Γ)
    (t : Pf Γ (test φ C D w) 51) (px : Pf Γ (op p x u) 24)
    (uy : Pf Γ (op u y w) 24) : Pf Γ (lookup φ C D p x y) 18500 := by
  have sz : depth (lookup φ C D p x y) ≤ 4000 := (depth_rename ..).le.trans (s.trans (by decide))
  have fs := factsSize s C.succ.succ.succ.succ D.succ.succ.succ.succ w.succ.succ.succ.succ 3 2 1 0
  unfold test at t
  refine pad (openPair (Q:=lookup φ C D p x y) (e:=18096) t
    (by rw [depth_ex,depth_ex]; omega) sz ?_) (by decide)
  intro Δ i t₁
  rw [renameLookup]
  refine openPair (e:=18000) t₁ (fs.trans (by decide))
    ((depth_rename ..).le.trans (s.trans (by decide))) ?_
  intro Θ j t₂
  rw [renameLookup]
  have k := comp i j
  exact decode (u:=u.succ.succ.succ.succ) s (E.map k) t₂ (carry k px) (carry k uy)

theorem Rows.read (h : Rows Γ φ C D L X) (E : Order.EqEnv Γ)
    (inTable : Pf Γ (hasF X p x y) 0) : Pf Γ (lookup φ C D p x y) 19000 := by
  have sz : depth (lookup φ C D p x y) ≤ 5000 :=
    (depth_rename ..).le.trans (h.small.trans (by decide))
  refine pad (openAt (Q:=lookup φ C D p x y) (e:=18548) inTable
    (of_decide_eq_true rfl) sz ?_) (by decide)
  intro Δ i a
  rw [renameLookup]
  have ha := Hit.mk a (by exact of_decide_eq_true rfl)
  refine openAt (e:=18500) ha.right.pf (of_decide_eq_true rfl)
    ((depth_rename ..).le.trans (h.small.trans (by decide))) ?_
  intro Θ j b
  rw [renameLookup]
  have hb := Hit.mk b (by exact of_decide_eq_true rfl)
  have k := comp i j
  have row := (((h.map k).atRow 0).left.ap hb.right.pf).right
  exact evaluate (w:=0) (u:=1) h.small (E.map k) row.pf (carry j ha.left.pf) hb.left.pf

end AtomicTable
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross
end
