import Q5Bounds.Q5.Lower.Frontend.CodePermutationParts
import Q5Bounds.Q5.Lower.Frontend.CodePermutationChoice
import Q5Bounds.Q5.Lower.Frontend.CodeRowRankLevel

/-! # Rank witnesses below a Kuratowski pair

The outer set contains the doubleton of the two components. Opening two
successive bounds on members exhibits a common level for both components,
with two strict ordinal steps to spare for rebuilding the pair. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Theory (ordinalFormula)
open Order.Compose (Ground Hit lowerOfIn lowerBound lowerDepth bounded boundedDepth
  ordinalDown renIn renOrd)
variable {l r ν γ δ : Fin n}

/-- A bound valid for all members of a single set. -/
theorem byLower {a : Nat} (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) d)
    (h : Pf Γ (inLevelF v ν) e) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ δ, Pf Δ (.mem δ (f ν)) 24 → Pf Δ (bounded (f v) δ) 24 → Pf Δ (rename f Q) a) :
    Pf Γ Q (max (max d e) (max a (2^100))+200) := by
  have z := lowerOfIn (k.uniformAt o) h
  have b := Hit.mk z ((lowerDepth ..).trans (by decide))
  have t := b.opened.size
  refine pad (openAt (Q:=Q) (e:=a) z (t.trans (by decide)) (s.trans (by decide)) ?_) (by omega)
  intro Θ i _
  exact body i 0 b.opened.left.pf b.opened.right.pf

theorem atBound (b : Pf Γ (bounded x γ) 24) (h : Pf Γ (.mem y x) 80) :
    Pf Γ (inLevelF y γ) 81 := by
  have a := (Hit.mk b ((boundedDepth ..).trans (by decide))).atSlot y
  rw [rename,renIn] at a
  exact (a.ap h).pf

private theorem citeIn (h : Pf Γ (inLevelF x γ) 81) (s : depth Q ≤ 4000)
    (body : Pf (inLevelF x γ :: Γ) Q d) : Pf Γ Q (max 81 d+3) := by
  have t := dep_in x γ
  apply (h.cut body).enlarge _ (by omega)
  simp only [price,depth,K]; omega

/-- The two components occur at the same level strictly below an
intermediate ordinal. The client may use both facts at height 24. -/
theorem byPairRank (k : Ground Γ) (o : Pf Γ (ordinalFormula ν) 160)
    (h : Pf Γ (inLevelF v ν) 24) (q : Pf Γ (ordered l r v) 48) (s : depth Q ≤ 4000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ γ δ, Pf Δ (.mem γ δ) 24 → Pf Δ (.mem δ (f ν)) 24 →
        Pf Δ (inLevelF (f l) γ) 24 → Pf Δ (inLevelF (f r) γ) 24 → Pf Δ (rename f Q) d) :
    Pf Γ Q (max d (2^100)+1200) := by
  refine pad (byParts (Q:=Q) (e:=max d (2^100)+950) q s ?_) (by omega)
  intro m Δ f i a b parts
  have ox := carry i o
  rw [renOrd] at ox
  have hx := Order.Compose.Rank.carryIn i h
  have E := (k.map i).equality
  have w := E.rightMem parts.outer
  have left := E.leftMem parts.both
  have right := E.rightMem parts.both
  refine pad (byLower (Q:=rename f Q) (a:=max d (2^100)+650) (k.map i) ox hx
    (by rw [depth_rename]; exact s) ?_) (by omega)
  intro p Θ g j δ dn vb
  have og := carry j ox
  rw [renOrd] at og
  have od := ordinalDown og dn
  have bh := atBound vb (y:=g b) (carry j w)
  rw [Line.rename_comp]
  refine pad (byLower (Q:=rename (g ∘ f) Q) (a:=max d (2^100)+300) (k.map (comp i j)) od bh
    (by rw [depth_rename]; exact s) ?_) (by omega)
  intro p' Λ σ t γ gd bb
  rw [Line.rename_comp]
  have z := comp (comp i j) t
  have ll := atBound bb (y:=σ (g (f l))) (carry (comp j t) left)
  have rr := atBound bb (y:=σ (g (f r))) (carry (comp j t) right)
  let A := inLevelF (σ (g (f l))) γ
  let B := inLevelF (σ (g (f r))) γ
  have u := comp (plusHyp Λ A) (plusHyp (A :: Λ) B)
  refine pad (citeIn (d:=max 81 d+3) ll (by rw [depth_rename]; exact s)
    (citeIn (d:=d) (extra A rr) (by rw [depth_rename]; exact s) ?_)) (by omega)
  have zu := comp z u
  exact body zu γ (σ δ) (extra B (extra A gd)) (extra B (extra A (carry t dn)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)

end Total

end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
