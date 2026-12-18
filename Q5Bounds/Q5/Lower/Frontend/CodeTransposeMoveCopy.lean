import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMove
import Q5Bounds.Q5.Lower.Frontend.CodeMixedSegmentBound
import Q5Bounds.Q5.Lower.Frontend.CodeGroundList

/-! # Reducing local copies to the existence of a total offset graph

Separate the segment using the two raw index bounds. Once its ordinal
β is below τ, the remaining existence statement mentions neither
condition. A total admissible graph for τ starting at β supplies a
single local copy for both displacement and support.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K N get ap pad carry comp)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (coordinateF dep_coord)
open SetArithmetic (rename)
open Q5Bounds.Frontend.SetProof.Order (extra EqEnv)
open Order.Compose (Hit Goal done iffF renCoord)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Decide
open private Line.rename_and Line.rename_ex from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {M S b c p t τ β G i j : Fin n}

open Order.Compose (raw renRaw depthRaw)
open Order.Compose.Joint.Ordinals (Inputs)

def segmentRule : GroundRules.Rule :=
  GroundRules.Rule.separate segmentTest (by decide) (by
    simp only [segmentTest,Table.under,depth_ex,depth_and,usedDepth,Switch.orDepth,depth]
    decide)

theorem segmentRule_eq : segmentRule.sentence = segmentLaw := rfl

def totalAt (τ β : Fin n) :=
  ex (andF (Table.admissible 0 τ.succ β.succ) (Table.initial 0 τ.succ))

theorem totalSize (τ β : Fin n) : depth (totalAt τ β) ≤ 100 := by
  simp only [totalAt,depth_and,Table.depGraph,Table.initial,depth_ex,Table.depEntry,depth]
  decide

theorem renTotal (f : Fin n → Fin m) :
    rename f (totalAt τ β) = totalAt (f τ) (f β) := by
  simp only [totalAt,Line.rename_ex,Line.rename_and,Table.renAdm]
  rfl

def Totals (Γ : List (HF.Formula n)) (b : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ τ β, Pf Δ (.mem τ (f b)) 0 → Pf Δ (coordinateF τ) 0 →
      Pf Δ (.mem β τ) 24 → Pf Δ (totalAt τ β) (2^219)

theorem Totals.map (a : Totals Γ b) (i : Force.extend f Γ Δ) :
    Totals Δ (f b) := fun j => a (comp i j)

private theorem mark (seg : Pf Γ (Table.segment p t τ β) 24) (lt : Pf Γ (.mem β τ) 24)
    (r : Pf Γ (andF (Table.admissible G τ β) (Table.initial G τ)) 0) :
    Pf Γ (copied p t τ) 96 := by
  have w : Goal Γ (copy p t τ β G) 72 := (done seg).leftRight ((done lt).leftRight (done r))
  have g : Goal Γ (copied p t τ) 96 := by
    refine Goal.witness β ?_
    rw [Line.rename_ex]
    apply Goal.witness G
    rw [renCopy,renCopy]
    exact w
  exact g ((copiedDepth ..).trans (by decide))

theorem copyOfTotal (seg : Pf Γ (Table.segment p t τ β) 24) (lt : Pf Γ (.mem β τ) 24)
    (h : Pf Γ (totalAt τ β) (2^219)) :
    Pf Γ (copied p t τ) (2^219+48) := by
  have u := totalSize τ β
  rw [totalAt,depth_ex] at u
  refine openAt (Q:=copied p t τ) (e:=96) h (by omega)
    ((copiedDepth ..).trans (by decide)) ?_
  intro Δ i r
  have q := carry i seg
  rw [Table.renSeg] at q
  rw [renCopied]
  exact mark (G:=0) q (carry i lt) r

private theorem segmentFromRaw (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (law : Order.closed n segmentLaw ∈ Γ) (h : Pf Γ (raw p) 1024) (l : Pf Γ (raw t) 1024)
    (co : Pf Γ (coordinateF τ) 0) :
    Pf Γ (ex (andF (Table.segment p.succ t.succ τ.succ 0) (.mem 0 τ.succ))) (2^113) := by
  let i := comp (plusHyp Γ (raw p)) (plusHyp (raw p :: Γ) (raw t))
  have z := outerSegment (p:=p) (t:=t) (k.map i) (i _ irr) (i _ law)
    (extra (raw t) (extra (raw p) co))
    ⟨get (.tail _ List.mem_cons_self),(depthRaw ..).trans (by decide)⟩
    ⟨get List.mem_cons_self,(depthRaw ..).trans (by decide)⟩
  exact pad ((z.inlineProof (extra (raw p) l)).inlineProof h) (by decide)

theorem copiesOfTotals (k : Inputs Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (law : Order.closed n segmentLaw ∈ Γ) (h : Pf Γ (raw p) 1024) (l : Pf Γ (raw t) 1024)
    (tot : Totals Γ b) : Copies Γ b c p t := by
  intro m Δ f i τ hi _ co
  have hp := carry i h
  have ht := carry i l
  rw [renRaw] at hp ht
  have u := segmentFromRaw (k.map i) (i _ irr) (i _ law) hp ht co
  refine pad (openAt (Q:=copied (f p) (f t) τ) (e:=2^219+48) u
    (by simp only [depth_and,Table.depSegment,depth]; decide)
    ((copiedDepth ..).trans (by decide)) ?_) (by decide)
  intro Θ j z
  have w := Hit.mk z (by simp only [depth_and,Table.depSegment,depth]; decide)
  have v := carry j co
  rw [renCoord] at v
  have r := tot (comp i j) τ.succ 0 (carry j hi) v w.right.pf
  rw [renCopied]
  exact copyOfTotal w.left.pf w.right.pf r

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
