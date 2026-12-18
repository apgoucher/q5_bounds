import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportCoordinate
import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseSupportLayers

/-! # The rank clause of mixed raw support -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {b x c L N : Fin n}

open Q5Bounds.Choice.SetForcing.Term (rowF hasF unionF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open GraphKit.Orders (stepF dep_fire inLevelF cutF dep_cut)
open Q5Bounds.Frontend.SetProof.Decide
variable {M V H B D η e w τ i p y a δ T g t ρ U C : Fin n} {Q : HF.Formula n}

open GraphKit.Orders (coordinateF dep_coord dep_in)
open GraphKit.Orders (regularF)
variable {s r : Fin n}
variable {θ α β j x' a' b' : Fin n}
open Greatest.Permutation (openRow)

private theorem onNew (h : SupportData Γ B D s η δ)
    (c : Covers Γ false B D η e θ β) (g : Guard Γ B D η e w p y τ i x a b 144)
    (reg : Pf Γ (regularF θ) 24) (low : Pf Γ (inLevelF w θ) 0)
    (layer : Rank.Layer Γ β) (steps : Rank.Steps Γ β r 4) :
    Pf Γ (inLevelF w r) (2^236) := by
  let A := HF.Formula.mem τ β
  let B := rowF w τ i x b
  let C := HF.Formula.mem i τ
  let X := inLevelF x τ
  let Y := inLevelF b τ
  have src := g.typedAt h
  have lt := belowMixed h c g reg low layer.ordinal
  let u := Force.comp (Force.comp (Force.comp (Force.comp (Joint.push Γ A)
    (Joint.push _ B)) (Joint.push _ C)) (Joint.push _ X)) (Joint.push _ Y)
  have v := buildRank (τ:=τ) (w:=w) (i:=i) (x:=x) (a:=b) (layer.map u) (steps.map u)
    (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    ⟨get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),src.left.size⟩
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ List.mem_cons_self))
    (get List.mem_cons_self)
  have z := (done v).imp.imp.imp.imp.imp
  have size : depth (A.imp (B.imp (C.imp (X.imp (Y.imp (inLevelF w r)))))) ≤ 430 := by
    have s₁ : depth B ≤ 64 := of_decide_eq_true rfl
    have s₂ : depth X ≤ 60 := dep_in ..
    have s₃ : depth Y ≤ 60 := dep_in ..
    have s₄ := dep_in w r
    simp only [A,C,depth]; omega
  exact pad (ap (ap (ap (ap (ap (z size) lt) src.left.pf) src.right.right.left.pf)
    src.right.right.right.left.pf) src.right.right.right.right.pf) (by decide)

private theorem onMixed (h : SupportData Γ B D s η δ)
    (c : Covers Γ false B D η e θ β) (mix : Pf Γ (spec M V H B D η e) 0)
    (reg : Pf Γ (regularF θ) 24) (mem : Pf Γ (.mem w M) 0) (low : Pf Γ (inLevelF w θ) 0)
    (old : Hit Γ (rank H θ α) 24) (lt : Pf Γ (.mem α β) 24)
    (layer : Rank.Layer Γ β) (steps : Rank.Steps Γ β r 4) :
    Pf Γ (inLevelF w r) (2^236+400) := by
  let P := HF.Formula.mem w H
  let U := fresh B D η e w
  let j := Joint.push Γ U
  let i := Joint.push Γ P
  have y := (old.under P).atSlot w
  simp only [rename,renIn] at y
  have z := (y.ap (get (u:=P) (d:=0) List.mem_cons_self)).ap (extra P low)
  have first := retainRank (layer.map i) (steps.map i) z.pf (extra P lt)
  have second : Pf (U :: Γ) (inLevelF w r) (2^236+339) := by
    refine withFresh (B:=B) (D:=D) (η:=η) (e:=e) (w:=w) (d:=2^236)
      (get List.mem_cons_self) (Order.Compose.small (dep_in ..)) ?_
    intro m Δ f u p y τ i x a b g
    let v := Force.comp j u
    have k := carry v reg
    rw [renReg] at k
    rw [renIn]
    exact onNew (h.map v) (c.map v) g k (Rank.carryIn v low) (layer.map v) (steps.map v)
  exact pad (Decide.Graph.casesOr (read mix mem) (Order.Compose.small (dep_in ..))
    first second) (by decide)

private theorem boundRows (h : SupportData Γ B D s η δ)
    (c : Covers Γ false B D η e θ β) (mix : Pf Γ (spec M V H B D η e) 0)
    (reg : Pf Γ (regularF θ) 24) (old : Hit Γ (rank H θ α) 24)
    (lt : Pf Γ (.mem α β) 24) (layer : Rank.Layer Γ β)
    (steps : Rank.Steps Γ β r 4) (next : Pf Γ (.mem r θ) 24) :
    Goal Γ (ranks M θ) (2^236+444) := by
  let P := HF.Formula.mem 0 M.succ
  let I := inLevelF 0 θ.succ
  let u := Force.comp (added P Γ) (Joint.push _ I)
  have a := carry u mix
  have o := carry u reg
  have t := old.map u
  rw [specMap] at a
  rw [renReg] at o
  rw [renRank] at t
  have v := onMixed (w:=0) (h.map u) (c.map u) a o
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    t (carry u lt) (layer.map u) (steps.map u)
  apply Goal.witness (P:=andF (.mem 0 θ.succ) (rank M.succ θ.succ 0)) r
  rw [Line.rename_and,renRank]
  exact (done next).leftRight (done v).imp.imp.all

private theorem atCommon (h : SupportData Γ B D s η δ)
    (c : Covers Γ false B D η e θ β) (mix : Pf Γ (spec M V H B D η e) 0)
    (reg : Pf Γ (regularF θ) 24) (old : Hit Γ (rank H θ α) 24)
    (lt : Pf Γ (.mem α β) 24) (top : Pf Γ (.mem β θ) 24) :
    Goal Γ (ranks M θ) (2^236+1032) := by
  intro sz
  have L := supportLayer h.laws.ground reg top
  refine fourLevels (d:=2^236+444) h.laws.ground reg top sz ?_
  intro m Δ f i r steps next
  have z := old.map i
  have o := carry i reg
  have a := carry i mix
  rw [specMap] at a
  rw [renReg] at o
  rw [renRank] at z
  have v := boundRows (h.map i) (c.map i) a o z (carry i lt) (L.map i) steps next
  have size := (depth_rename f _).le.trans sz
  simp only [ranks,Line.rename_ex,Line.rename_and,renRank,rename] at size ⊢
  exact v size

theorem mixedRanks (h : SupportData Γ B D s η δ) (reg : Pf Γ (regularF θ) 0)
    (old : Hit Γ (ranks H θ) 123) (mix : Pf Γ (spec M V H B D η e) 0)
    (c : Common Γ B D η e) : Goal Γ (ranks M θ) (2^240) := by
  let P := andF (.mem 0 θ.succ) (rank H.succ θ.succ 0)
  let i := added P Γ
  have r := carry i reg
  rw [renReg] at r
  apply Goal.raise (d:=max 123 (2^236+1032+2^239)+48) _ (by decide)
  refine old.elim (e:=2^236+1032+2^239) ?_
  rw [ranks,Line.rename_ex,Line.rename_and,renRank]
  intro sz
  refine c i false θ.succ 0 r old.opened.left.pf (Q:=ranks M.succ θ.succ)
    (d:=2^236+1032) sz ?_
  intro m Δ f u β top hi cov
  have j := Force.comp i u
  have o := carry j reg
  have a := carry j mix
  have t := old.opened.right.map u
  rw [renReg] at o
  rw [specMap] at a
  rw [renRank] at t
  have l := atCommon (h.map j) cov a (pad o (by decide)) t hi top
  have size := (depth_rename f _).le.trans sz
  simp only [ranks,Line.rename_ex,Line.rename_and,renRank,rename] at size ⊢
  exact l size

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
