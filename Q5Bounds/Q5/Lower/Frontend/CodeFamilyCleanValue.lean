import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBase
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphCoverage

/-! # Every member of a numerical check is a tag in the value filter

Suppose z ∈ S₀ and t ∈ z. By Separation, z checks some x ∈ W.
Open its graph and use the first row at t. This provides b ∈ x, a
graph entry (b,y), and a tag of y equal to t. Transitivity of W gives
b ∈ W. Coverage at b yields a check in L and uniqueness. Compare the
entry's check with this check to conclude y ∈ L. The value filter
therefore contains y and the same tag witnesses the desired property
of t.

Use the graph coverage lemmas with height C = 2^243 + 2^225. Both
uses of coverage are applications, so the input height contributes
only once. Membership of y in the filter costs at most C+224. The
witness introduction and four eliminations fit inside C+512.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.Family
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt pad get ap carry comp)
open Order.Compose (Hit Goal done)
open CheckSeparation
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {a b c C g p t u v x y z L W U S₀ S : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Graph.reasonDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecideChildren
attribute [local irreducible] checkAt

structure CleanValues (Γ : List (HF.Formula n)) (W L S₀ : Fin n) : Prop where
  eq : Order.EqEnv Γ
  nums : Pf Γ (numbers W) 512
  cov : Pf Γ (covered W L) FamilyGraph.C
  values : Pf Γ (describe .values L W W S₀) 0

theorem CleanValues.map (h : CleanValues Γ W L S₀) (i : Force.extend f Γ Δ) :
    CleanValues Δ (f W) (f L) (f S₀) := by
  have c := carry i h.cov
  rw [renCovered] at c
  exact ⟨h.eq.map i,carryNumbers i h.nums,c,carryDescription i h.values⟩

theorem CleanValues.child (h : CleanValues Γ W L S₀)
    (m : Pf Γ (.mem x W) 24) (r : Pf Γ (.mem b x) 24)
    (good : Pf Γ (Graph.good g) 24) (row : Pf Γ (entry g b y) 24) :
    Pf Γ (.mem y S₀) (FamilyGraph.C + 224) := by
  have bw := FamilyGraph.childInW h.nums h.cov (pad m (by decide)) r
  have byDomain := FamilyGraph.domainOf h.nums h.cov bw
  have chk := Graph.childCheck good row
  have yl := FamilyGraph.inLevelOf h.eq byDomain chk
  have cond : Goal Γ (childAt y W) (FamilyGraph.C+72) := by
    refine Goal.witness b ?_
    rw [Line.rename_and,renCheck]
    exact (done bw).leftRight (done chk)
  exact pad (CheckSeparation.put h.values yl (cond ((valueDepth ..).le.trans (by decide))))
    (by decide)

private theorem openPair {P Q : HF.Formula (n+1)}
    (h : Hit Γ (ex (andF P Q)) d)
    (k : let Δ := andF P Q :: Γ.map (rename Fin.succ)
      Force.extend Fin.succ Γ Δ → Hit Δ P 24 → Hit Δ Q 24 → Pf Δ (tagged S₀.succ t.succ) e) :
    Pf Γ (tagged S₀ t) (max d e+48) := by
  refine h.elim (e:=e) ?_ ((taggedDepth ..).le.trans (by decide))
  rw [renTagged]
  exact done (k (Order.added _ Γ) h.opened.left h.opened.right)

private theorem tagFromRow (h : CleanValues Γ W L S₀) (m : Pf Γ (.mem x W) 24)
    (good : Pf Γ (Graph.good g) 24) (r : Pf Γ (Graph.reason g x t) 550) :
    Pf Γ (tagged S₀ t) (FamilyGraph.C + 356) := by
  refine openPair (e:=FamilyGraph.C+308)
    (Hit.mk r ((Graph.reasonDepth ..).trans (by decide))) ?_
  intro Δ i b v
  refine openPair (e:=FamilyGraph.C+260) v ?_
  intro Θ j entry' tag
  have k := comp i j
  have g' := carry k good
  rw [Graph.goodMap] at g'
  have z := (h.map k).child (carry k m) (carry j b.pf) g' entry'.pf
  refine Goal.witness 0 ?_ ((taggedDepth ..).le.trans (by decide))
  rw [Line.rename_and,Graph.tagMap]
  exact (done z).leftRight (done tag.pf)

private theorem tagFromCheck (h : CleanValues Γ W L S₀) (m : Pf Γ (.mem x W) 24)
    (chk : Pf Γ (checkAt z x) 24) (inZ : Pf Γ (.mem t z) 24) :
    Pf Γ (tagged S₀ t) (FamilyGraph.C + 404) := by
  have q := Hit.mk chk ((checkHeight ..).le.trans (by decide))
  rw [Graph.checkEq] at q
  refine openPair (e:=FamilyGraph.C+356) q ?_
  intro Δ i good row
  have why := Graph.justify (pad good.pf (by decide)) (pad row.pf (by decide))
    (t:=t.succ) (pad (carry i inZ) (by decide))
  exact tagFromRow (h.map i) (carry i m) good.pf why

theorem CleanValues.taggedOf (h : CleanValues Γ W L S₀) (m : Pf Γ (.mem z S₀) 0)
    (inZ : Pf Γ (.mem t z) 24) : Pf Γ (tagged S₀ t) (FamilyGraph.C + 452) := by
  have q : Hit Γ (childAt z W) 51 :=
    ⟨takeTest h.values m,(valueDepth ..).le.trans (by decide)⟩
  refine openPair (e:=FamilyGraph.C+404) q ?_
  intro Δ i xw chk
  exact tagFromCheck (h.map i) xw.pf chk.pf (carry i inZ)

end Q5Bounds.Frontend.SetProof.Decide.Family
end
