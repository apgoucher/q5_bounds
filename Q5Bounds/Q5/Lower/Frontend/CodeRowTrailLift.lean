import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailComparisons
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailSmall

/-! # The comparison and flag interfaces suffice for the path search

Decode the two nested pair graphs of a proof line in the context in
which its positive equality is requested. The root test and every
later test use this same derivation. For the pair of premises the
actual payload supplied by the outer test is the common output slot.
-/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open MatrixEval (P)
open MP.Witness.Reach (Base num)
open Strong (Pf pad)
open GraphKit (depth)
variable {n : Nat} {Γ : List (HF.Formula n)}
  {L Z X l D M w r r' b i h k v x y : Fin n} {p : P}

private theorem treePrice (L Z X l D M i h k v : Fin n) :
    price (Probe.bad treeTest L Z X l D M i h k v) + 64 ≤ Strong.K := by
  have a : Prepared Loaded.loaded :=
    ((((((Prepared.start.push 2).push 3).push 4).push 5).push 6).push 7).push 8
  apply Strong.room
  change depth (Loaded.loaded.view (Probe.pack v k h i M D l L Z X) treeTest) ≤ 4000
  exact (a.bound ..).trans (by decide +kernel)

theorem Comparisons.treeCheck (c : Comparisons) (A : Base Γ)
    (ni : Pf Γ (number i) 0) (nh : Pf Γ (number h) 0)
    (nk : Pf Γ (number k) 0) (nv : Pf Γ (number v) 0)
    (s : Pf Γ (Recognize.shape i h k v) 0) :
    Pf Γ (Probe.bad treeTest L Z X l D M i h k v) (2^235) := by
  refine pad (nativeTree (d:=2^232) A s (treePrice ..) ?_) (by decide)
  intro m Δ f j t nt inner outer
  rw [Probe.badMap]
  exact c.two (A.map j) (num j ni) (num j nh) (num j nk) (num j nv) nt inner outer

theorem Comparisons.readTree (c : Comparisons) (A : Base Γ)
    (nL : AddSeed.Pf Γ (number L) 0) (si : Small Γ L i 0)
    (nh : Pf Γ (number h) 0) (nk : Pf Γ (number k) 0) (nv : Pf Γ (number v) 0)
    (s : Pf Γ (Recognize.shape i h k v) 0) : TreeRead Γ L Z X l D M i h k v := by
  obtain ⟨head,label,value⟩ := smallTree A nL si nh nk nv s
  exact ⟨head.raise (by decide),label.raise (by decide),value,
    c.treeCheck A si.num nh nk nv s⟩

theorem Comparisons.readFork (c : Comparisons) (A : Base Γ)
    (nL : AddSeed.Pf Γ (number L) 0) (sv : Small Γ L v (2^230))
    (nx : Pf Γ (number x) 0) (ny : Pf Γ (number y) 0)
    (hxy : Pf Γ (Native.pair v x y) 0) : ForkRead Γ L Z X l D M i h k v x y := by
  obtain ⟨left,right⟩ := smallFork A nL sv nx ny hxy
  exact ⟨left.raise (by decide),right.raise (by decide),
    c.payload A nx ny sv.num (nativePair A hxy)⟩

theorem comparisonsEncoding (ar : Flag.Arithmetic) (c : Comparisons)
    (A : Base Γ) (s : Setup Γ L Z X l D M w r r' b i h k v) :
    Encoding Γ L Z X l D M w := by
  refine ⟨?_,?_,fun j => Flag.direct ar A s j,fun j => Flag.left ar A s j,
    fun j => Flag.right ar A s j⟩
  · intro m Δ f j i h k v si nh nk nv g
    exact c.readTree (A.map j) (DecoderArithmetic.Values.num j s.bound.nl) si nh nk nv g
  · intro m Δ f j i h k v x y sv nx ny g
    exact c.readFork (A.map j) (DecoderArithmetic.Values.num j s.bound.nl) sv nx ny g

theorem comparisonsLifted (ar : Flag.Arithmetic) (c : Comparisons) : Lifted := by
  intro n Γ L Z X l D M w r r' b i h k v p A hp s
  have check := c.treeCheck (L:=L) (Z:=Z) (X:=X) (l:=l) (D:=D) (M:=M)
    (i:=i) (h:=h) (k:=k) (v:=v) A
    (s.line.node.enlarge (by decide) le_rfl)
    (s.line.head.enlarge (by decide) le_rfl)
    (s.line.label.enlarge (by decide) le_rfl)
    (s.line.payload.enlarge (by decide) le_rfl)
    (s.line.fields.enlarge (by decide) le_rfl)
  exact ⟨c.first A s,Flag.hit ar A s,pad check (by decide),Flag.recoverAt ar A s,
    encodeDescent hp A (comparisonsEncoding ar c A s)⟩

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
