import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRank

/-! # The graph of a short sequence of measure sets belongs to the fifth power -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth)
open Force (Pf T get comp carry named tr Bundle edge carryValid carryEdge carryTr)
open Measure.Pinned (targetSite)
open Atoms.EqLogic (memAt eqAt carryEq)
open Superhuge (subset mapOn both)
open Measure.Seed (indexed inAll atEach hasHit traced sliced hit defines)
open private Listing.basis from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Listing.atomicAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankTrans
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {ps : List (HF.Formula 5)} {f : Fin n → Fin m} {α : Fin 19 → Fin n}
  {W M L H q p k j S u x y z a b i g δ C D J s : Fin n}
  {t : Fin 6 → Fin n} {ρ : Fin 7 → Fin n}
attribute [local irreducible] tr memAt eqAt
namespace SupportedIndex
open Measure (Pr take pad ap specialize)
open Q5Bounds.Frontend.SetProof.Order (closed)
open Measure.Seed.Support (Env recordF)
open Measure.Seed.Support.Pick (covers)
open Q5Bounds.Theory (transitiveFormula)
open private Fifth.row Fifth.raise from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureRegressionRank
open private Nested.pw Nested.first Nested.step Nested.trans
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureSeedSubset
open private Checked.Card.power Checked.Card.includeSub
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardBound

-- g, δ, i, A, the six levels and the seven selected slots.
def tests : List (HF.Formula 17) :=
  [mapOn 0 1 13, .mem 1 11, .mem 11 4, transitiveFormula 4, defines 13 14 15 16,
    rename (two 6 14) covers, Nested.pw 4 5, Nested.pw 5 6, Nested.pw 6 7, Nested.pw 7 8,
    Nested.pw 8 9, closed 17 Order.eqRefl,closed 17 Order.eqSymm,
    closed 17 Order.eqTrans,closed 17 Order.eqMem]

theorem sizes : ∀ q ∈ tests, depth q ≤ 2^220 := by
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  decide +kernel

private theorem env : Env tests :=
  ⟨List.get_mem tests (11 : Fin 15),List.get_mem tests (12 : Fin 15),
    List.get_mem tests (13 : Fin 15),List.get_mem tests (14 : Fin 15)⟩

private theorem map : Pr tests (mapOn 0 1 13) 0 := take List.mem_cons_self

theorem indices : Pr tests (indexed 0 1) 715 := Env.indices env map

theorem function : Pr tests (functional 0) 24 :=
  map.left (by decide +kernel)

private theorem smallIndices : Pr tests (subset 1 6) 180 := by
  have δk : Pr tests (.mem 1 11) 0 := take (List.get_mem tests (1 : Fin 15))
  have kl : Pr tests (.mem 11 4) 0 := take (List.get_mem tests (2 : Fin 15))
  have law : Pr tests (transitiveFormula 4) 0 := take (List.get_mem tests (3 : Fin 15))
  have p₁ : Pr tests (Nested.pw 4 5) 0 := take (List.get_mem tests (6 : Fin 15))
  have p₂ : Pr tests (Nested.pw 5 6) 0 := take (List.get_mem tests (7 : Fin 15))
  have l₁ := Nested.first law p₁
  have l₂ := Nested.step p₁ p₂ l₁
  have d : Pr tests (.mem 1 4) 6 :=
    ap (specialize (ap (specialize law 11 (by decide)) kl) 1 (by decide)) δk
  have dl : Pr tests (subset 1 4) 7 := ap (specialize law 1 (by decide)) d
  exact pad (Nested.trans (Nested.trans dl l₁) l₂) (by decide)

private theorem smallValues : Pr tests (subset 13 6) 72 := by
  let P := HF.Formula.mem (0 : Fin 18) 14
  let Ξ := P :: tests.map (rename Fin.succ)
  have a : Pr tests (defines 13 14 15 16) 0 := take (List.get_mem tests (4 : Fin 15))
  have b : Pr tests (.all (.imp (subset 0 15) (.mem 0 7))) 0 := take (List.get_mem tests (5 : Fin 15))
  have d : Pr Ξ (both P (andF (subset 0 15) (hit 16 17 0))) 2 :=
    Order.AtRank.extra P (a.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl)
  have cover : Pr Ξ (.imp (subset 0 15) (.mem 0 7)) 2 :=
    Order.AtRank.extra P (b.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl)
  have ss := (ap (d.left (by decide +kernel)) (take (d:=0) List.mem_cons_self)).left
    (by decide +kernel)
  exact (ap cover ss).impI.allI.enlarge (by decide +kernel) (by decide)

private theorem graph (h : Pr tests (subset 1 6) 180) (v : Pr tests (subset 13 6) 72) :
    Pr tests (.mem 0 9) 1000 := by
  let A := subset (1 : Fin 17) 6
  let B := subset (13 : Fin 17) 6
  let Θ := B :: A :: tests
  have p₃ : Pr Θ (Nested.pw 6 7) 0 := take (.tail _ (.tail _ (List.get_mem tests (8 : Fin 15))))
  have p₄ : Pr Θ (Nested.pw 7 8) 0 := take (.tail _ (.tail _ (List.get_mem tests (9 : Fin 15))))
  have p₅ : Pr Θ (Nested.pw 8 9) 0 := take (.tail _ (.tail _ (List.get_mem tests (10 : Fin 15))))
  have fn : Pr Θ (mapOn 0 1 13) 0 := take (.tail _ (.tail _ List.mem_cons_self))
  have rows : Pr Θ (.all (.imp (.mem 0 1) (ex (ex (recordF 0 2 14))))) 48 :=
    (fn.right (by decide +kernel)).right (by decide +kernel)
  let P := HF.Formula.mem (0 : Fin 18) 1
  let Δ := P :: Θ.map (rename Fin.succ)
  have next {Q : HF.Formula 17} {b : Nat} (h : Pr Θ Q b) :
      Pr Δ (rename Fin.succ Q) b := Order.AtRank.extra P (h.subst Fin.succ)
  have raw : Pr Δ (ex (ex (recordF 0 2 14))) 80 := by
    have r := rows.fresh.enlarge (show _ ≤ Measure.R by decide +kernel) le_rfl
    exact pad (ap (Order.AtRank.extra P r) (take (d:=0) List.mem_cons_self)) (by decide)
  have a : Pr Θ A 27 := take (.tail _ List.mem_cons_self)
  have b : Pr Θ B 40 := take List.mem_cons_self
  have z : Pr Δ (.mem 0 9) 612 :=
    Fifth.row (u:=7) (v:=8) (r:=9) (a:=2) (l:=14) (z:=0)
      (((env.push A).push B).next P) (next p₃) (next p₄) (next a) (next b) raw
  have sub : Pr Θ (subset 0 8) 618 := z.impI.allI.enlarge (by decide) le_rfl
  have out := Checked.Card.includeSub (u:=8) (v:=9) p₅ sub
  exact pad ((out.inlineProof (Order.AtRank.extra A v)).inlineProof h) (by decide)

theorem graphIn : Pr tests (.mem 0 9) 1000 := graph smallIndices smallValues

theorem valueIn : Pr (entry 0 2 3 :: tests) (.mem 3 9) 1000 := by
  have a := ((env.push (entry 0 2 3)).supported (i:=2) (a:=3)
    (Order.AtRank.extra _ map) (take List.mem_cons_self)).right (by decide +kernel)
  have p₁ : Pr tests (Nested.pw 4 5) 0 := take (List.get_mem tests (6 : Fin 15))
  have p₂ : Pr tests (Nested.pw 5 6) 0 := take (List.get_mem tests (7 : Fin 15))
  have p₃ : Pr tests (Nested.pw 6 7) 0 := take (List.get_mem tests (8 : Fin 15))
  have p₄ : Pr tests (Nested.pw 7 8) 0 := take (List.get_mem tests (9 : Fin 15))
  have p₅ : Pr tests (Nested.pw 8 9) 0 := take (List.get_mem tests (10 : Fin 15))
  have law : Pr tests (transitiveFormula 4) 0 := take (List.get_mem tests (3 : Fin 15))
  have b := Nested.step p₁ p₂ (Nested.first law p₁)
  have c := Nested.step p₂ p₃ b
  have d := Nested.step p₃ p₄ c
  have f := Nested.step p₄ p₅ d
  have l := Nested.trans (Nested.trans (Nested.trans smallValues c) d) f
  exact pad (Fifth.raise (Order.AtRank.extra _ l) a) (by decide)

end SupportedIndex
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.SeedTests
end
