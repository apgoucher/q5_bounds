import Q5Bounds.Q5.Lower.Frontend.CodeInitialRegularInputs
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankOrdinal
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBound
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexFirstLevel

/-! # The two ordinal ranks before either stage assumption -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf K get ap pad extend carry comp)
open Measure.Pinned (registered binary image ready emptyTail emptyProof renBinary bothWays)
open GraphKit.Premise (atIndex)
open Q5Bounds.Theory (ordinalFormula transitiveFormula)
open Q5Bounds.DoughertyJech.Embeddings.Relations (Basic resultF subF certificateFormula)
open Order.Compose (Hit done small sub level renLevel)
open Order.Compose
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {E x y z u v w κ l W R U L Y i a b r t : Fin n}
  {p q : HF.Formula n}

structure Core (Γ : List (HF.Formula n)) (E W R L Y κ l : Fin n) : Prop where
  upper : Enclose.Upper Γ L
  part : Section Γ E W R L Y
  rank : FunctionAt Γ E rankFormula
  domain : Pf Γ (total E R) 0
  inside : Pf Γ (.mem Y R) 0
  first : Pf Γ (Rho.rank L κ) 0
  second : Pf Γ (Rho.rank Y l) 0
  values : Pf Γ (.all (Rho.value 0)) 0
  ordinalId : Pf Γ (.all (Rho.F 0)) 0

theorem Core.map (c : Core Γ E W R L Y κ l) (j : Force.extend f Γ Δ) :
    Core Δ (f E) (f W) (f R) (f L) (f Y) (f κ) (f l) := by
  have b := carry j c.first
  have t := carry j c.second
  have o := carry j c.values
  have a := carry j c.ordinalId
  rw [Rho.renRank] at b t
  rw [rename,Rho.renValue] at o
  rw [rename,Rho.renF] at a
  exact ⟨c.upper.map j,c.part.map j,c.rank.map j,carry j c.domain,carry j c.inside,b,t,o,a⟩

variable (c : Core Γ E W R L Y κ l)
include c

theorem Core.ranks : Pf Γ (entry E κ l) 1200 ∧ Pf Γ (.mem κ W) 1500 ∧ Pf Γ (.mem l R) 800 :=
  c.rank.ranks c.domain c.part.back c.part.test c.part.wr c.part.ly c.inside c.first c.second

theorem Core.ord (r : Pf Γ (Rho.rank x y) d) :
    Pf Γ (ordinalFormula y) (max 4 d + 1) := by
  have t := Hit.mk c.values (by have := Rho.valueSize (0 : Fin (n+1)); rw [depth]; omega)
  have a := t.atSlot x
  rw [Rho.renValue] at a
  have b := a.atSlot y
  rw [rename,Rho.renRank,renOrd] at b
  exact (b.ap r).pf

open private Early.Index.DC.recover from Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalBound

theorem Core.insideImage (m : Pf Γ (.mem x W) 0) (o : Pf Γ (ordinalFormula x) 72) :
    Pf Γ (.mem x l) 1600 := by
  have t : Pf Γ ((HF.Formula.mem x W).imp (.mem x Y)) 2 :=
    (c.part.includeW.allE x).enlarge (of_decide_eq_true rfl) le_rfl
  have w := Rho.lower (s:=Y) (u:=l) (t:=x) (c.upper.eq.push (.mem x Y))
    (Order.extra _ c.second) (get List.mem_cons_self)
  exact Early.Index.DC.recover c.upper.eq (pad c.ordinalId (by decide)) o (w.inlineProof (ap t m))

theorem Core.critical : Pf Γ (.mem κ l) 3100 := by
  let j := Force.addContext Γ (.mem κ W)
  have k := (c.map j).insideImage (x:=κ) (get List.mem_cons_self)
    (Order.extra _ (pad (c.ord c.first) (by decide)))
  exact k.inlineProof c.ranks.2.1

theorem Core.point (mx : Pf Γ (.mem x L) d) : Pf Γ (entry E x x) (max 2 d + 1) :=
  ap (u:=.mem x L) (v:=entry E x x)
    ((c.part.fixed.allE x).enlarge (of_decide_eq_true rfl) le_rfl) mx

theorem Core.fixed (mx : Pf Γ (.mem x κ) 0) : Pf Γ (entry E x x) 237 :=
  c.point (c.upper.index c.first (pad mx (by decide)))

theorem Core.fixedBelow (xL : Pf Γ (.mem x L) 242) : Pf Γ (fixedOn E x) 255 := by
  let M := HF.Formula.mem 0 x.succ
  have j := Order.added M Γ
  have b := c.map j
  have t := b.upper.down (y:=0) (carry j xL) (get (d:=0) List.mem_cons_self)
  exact (done (b.point t)).imp.all (of_decide_eq_true rfl)

theorem Core.levelFixed (mx : Pf Γ (.mem x κ) 0) : Pf Γ (fixedLevel E x) 500 := by
  let M := level x.succ 0
  have j := Order.added M Γ
  have b := c.map j
  have xL := b.upper.index b.first (pad (carry j mx) (by decide))
  have t : Pf (M::Γ.map (rename Fin.succ)) M 0 := get List.mem_cons_self
  have v := applyClosed (P:=levelFormula) (x:=x.succ) (u:=0) (by decide +kernel)
    b.upper.levels xL (pad t (by decide))
  have c₀ := ((done t).leftRight ((done (b.point v)).leftRight (done (b.fixedBelow v))))
  let B := andF M (andF (entry E.succ 0 0) (fixedOn E.succ 0))
  have sz : depth (ex B) ≤ 430 := by
    have h₁ := levelDepth x.succ 0
    have h₂ : depth (entry E.succ 0 0) ≤ 30 := of_decide_eq_true rfl
    have h₃ : depth (fixedOn E.succ 0) ≤ 32 := of_decide_eq_true rfl
    simp only [B,M,depth_ex,depth_and]; omega
  have k := Deriv.exFresh (p:=B) (c₀ (by rw [depth_ex] at sz; exact Nat.le_of_add_right_le sz))
    (capGap (sz.trans (by decide)))
  exact pad ((c.upper.total x).elim (p:=ex B) (done k) sz) (by decide)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
