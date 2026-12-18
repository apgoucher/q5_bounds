import Q5Bounds.Q5.Lower.Frontend.CodeTransposeSegments

/-! # Single-valuedness of offsets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K N get ap pad carry comp)
open SetArithmetic (rename two three)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit iffF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S τ i j k : Fin n} {A B X : HF.Formula n}

namespace Table
variable {G H β γ q t u v l : Fin n}

open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphKit.Orders (coordinateF)

theorem renData (f : Fin n → Fin m) :
    rename f (data q t τ i j β G) =
      data (f q) (f t) (f τ) (f i) (f j) (f β) (f G) := by
  simp only [data,Line.rename_and,renSeg,renAdm]
  rfl

theorem openOffset (a : Pf Γ (offset q t τ i j) 9200)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β G, Hit Δ (data (f q) (f t) (f τ) (f i) (f j) β G) 0 →
      Pf Δ (.eq (f u) (f v)) d) : Pf Γ (.eq u v) (max 9200 d+96) := by
  let P := data q.succ.succ t.succ.succ τ.succ.succ i.succ.succ j.succ.succ 1 0
  refine openPair (A:=P) (Q:=.eq u v) a
    ((depData ..).trans (by decide)) (of_decide_eq_true rfl) ?_
  intro Δ f h
  exact go f 1 0 ⟨h,(depData ..).trans (by decide)⟩

theorem openOffsets (a : Pf Γ (offset q t τ i j) 9200) (b : Pf Γ (offset q t τ k l) 9200)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ β G γ H, Hit Δ (data (f q) (f t) (f τ) (f i) (f j) β G) 0 →
      Hit Δ (data (f q) (f t) (f τ) (f k) (f l) γ H) 0 →
      Pf Δ (.eq (f u) (f v)) d) : Pf Γ (.eq u v) (max 9200 d+192) := by
  refine pad (openOffset (u:=u) (v:=v) (d:=max 9200 d+96) a ?_) (by omega)
  intro m Δ f x β G p
  have w := carry x b
  rw [renOffset] at w
  refine openOffset (d:=d) w ?_
  intro s Λ g y γ H r
  have z := p.map y
  rw [renData] at z
  exact go (comp x y) (g β) (g G) γ H z r

theorem singleSmall (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (a : Pf Γ (offset q t τ i j) 9200) (b : Pf Γ (offset q t τ i k) 9200) :
    Pf Γ (.eq j k) 13719 := by
  refine openOffsets (d:=13527) a b ?_
  intro m Δ f x β G γ H p r
  exact compareEntries (E.map x) (ext.map x) (x _ law)
    p.left r.left p.right.right.left.pf r.right.right.left.pf
    p.right.right.right.pf r.right.right.right.pf

/-- The first field of `AgreementAt`. The coordinate hypothesis is only
needed for the other direction of the matching. -/
theorem single (E : Order.EqEnv Γ) (ext : Ext Γ) (law : Order.closed n equalAx ∈ Γ)
    (_ : Pf Γ (coordinateF τ) 9200)
    (a : Pf Γ (offset q t τ i j) 9200) (b : Pf Γ (offset q t τ i k) 9200) :
    Pf Γ (.eq j k) (2^198) :=
  pad (singleSmall E ext law a b) (by decide)

end Table

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
