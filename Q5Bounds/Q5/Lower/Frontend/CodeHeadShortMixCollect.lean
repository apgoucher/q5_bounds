import Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollect

/-! # Collecting over the keys of a projected history

The projection forgets the index in a key (j,q). For this reason the
projection need not be functional. We use the original functional graph
for collection and handle the extra initial condition separately. -/
set_option pp.maxSteps 900
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit
open Force (Pf get carry pad ap)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open Q5Bounds.Theory (ordinalFormula)
open GraphKit.Orders (inLevelF regularF)
open Q5Bounds.Frontend.SetProof.Decide
open GroundRules (Ready)
open CollectBounds (Collected)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Collect.solveAt from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectRead
open private Collect.liftRank Collect.liftIndex
  from Q5Bounds.Q5.Lower.Frontend.CodeSiteChooseCollectPoint
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {j : Fin n → Fin m} {M V H B D η e p y δ t θ α β G a b : Fin n}
  {Q : HF.Formula n} {index : Bool}

def Keyed (Γ : List (HF.Formula n)) (η G e t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p y, Pf Δ (entry (f e) p y) 144 → ∀ {d : Nat},
    (∀ {u} {Ξ : List (HF.Formula u)} {g : Fin m → Fin u}, Force.extend g Δ Ξ →
      Pf Ξ (.eq (g (f t)) (g y)) 0 → Pf Ξ .bot d) →
    (∀ {u} {Ξ : List (HF.Formula u)} {g : Fin m → Fin u}, Force.extend g Δ Ξ →
      ∀ k, Pf Ξ (inLevelF k (g (f η))) (2^200) →
        Pf Ξ (entry (g (f G)) k (g y)) 144 → Pf Ξ .bot d) →
    Pf Δ .bot (d + 2^216)

theorem Keyed.map (x : Keyed Γ η G e t) (i : Force.extend j Γ Δ) :
    Keyed Δ (j η) (j G) (j e) (j t) := fun f => x (Force.comp i f)

namespace Keyed
open Collect (predicate someBound)
private theorem byKey (k : SupportData Γ B D η η δ)
    (layer : Rank.Layer Γ β) (fn : Pf Γ (functional G) 168)
    (test : Pf Γ (stageTest index θ) 0) (hy : Pf Γ (.mem y D) 144)
    (link : Pf Γ (entry G p y) 144) (low : Pf Γ (inLevelF p η) (2^200))
    (c : Collected Γ (predicate index) (two G θ) η θ β) :
    Pf Γ (supportAt index y θ β) (2^232) := by
  have r := Collect.solveAt k.laws.ground.equality fn link low (Collect.imageBound k test hy) c
  let P := andF (.mem 0 β.succ) (CollectBounds.atPair (predicate index)
    (Fin.succ ∘ two G θ) p.succ 0)
  let i := added P Γ
  have h : Hit Γ (ex P) (2^231) :=
    ⟨r,Order.Compose.small (CollectBounds.belowSize (Collect.size index) (two G θ) β p)⟩
  have z := h.opened.right.pf
  rw [SetArithmetic.two_map] at z
  have v := Collect.usePoint (layer.map i) h.opened.left.pf
    (e:=G.succ) (p:=p.succ) (y:=y.succ) (carry i link) z
  refine pad (h.elim (p:=supportAt index y θ β) (e:=2^101) ?_
    (Order.Compose.small (supportSize ..))) (by decide)
  rw [renSupported]
  exact done v

private theorem changeValue (E : EqEnv Γ) (eq : Pf Γ (.eq t y) 0)
    (v : Pf Γ (supportAt index t θ β) 0) : Pf Γ (supportAt index y θ β) 2048 := by
  have a : ∀ i, Pf Γ (.eq (three t θ β i) (three y θ β i)) 24 :=
    Fin.cases (pad eq (by decide)) (Fin.cases (pad (E.refl _) (by decide))
      (Fin.cases (pad (E.refl _) (by decide)) fun i => i.elim0))
  have z := supportSize index (0 : Fin 3) 1 2
  have r := E.substitute _ (z.trans (by decide)) (three t θ β) (three y θ β) a
  rw [renSupported,renSupported] at r
  exact pad (ap r v) (by omega)

theorem covered (k : SupportData Γ B D η η δ)
    (fn : Pf Γ (functional G) 168) (test : Pf Γ (stageTest index θ) 0)
    (layer : Rank.Layer Γ β) (c : Collected Γ (predicate index) (two G θ) η θ β)
    (prior : Pf Γ (supportAt index t θ β) 0) (o : Keyed Γ η G e t) :
    Covers Γ index B D η e θ β := by
  intro m Δ f i p y _ _ hy link
  let P := supportAt index y (f θ) (f β)
  let N := P.imp .bot
  let u := Joint.push Δ N
  let v := Force.comp i u
  have no : Pf (N :: Δ) N 0 := get List.mem_cons_self
  have out : Pf (N :: Δ) .bot (2^232+1+2^216) := by
    refine o (d:=2^232+1) v p y (extra N link) ?_ ?_
    · intro l Ξ g h eq
      have j := Force.comp v h
      have a := carry j prior
      rw [renSupported] at a
      have r := carry h no
      unfold N P at r
      rw [rename,renSupported] at r
      exact pad (ap r (changeValue (k.laws.ground.equality.map j) eq a)) (by decide)
    · intro l Ξ g h key low val
      have j := Force.comp v h
      have C : Collected Ξ (predicate index) ((g ∘ f) ∘ two G θ) (g (f η)) (g (f θ)) (g (f β)) := c.map j
      rw [SetArithmetic.two_map] at C
      have a := byKey (k.map j) (layer.map j) (G:=g (f G)) (carry j fn)
        (Collect.carryStage j test) (carry (Force.comp u h) hy) val low C
      have r := carry h no
      unfold N P at r
      rw [rename,renSupported] at r
      exact ap r a
  have size : depth P ≤ 100 := supportSize ..
  refine ⟨out.impI.classical.enlarge ?_ (by decide),size.trans (by decide)⟩
  simp only [Force.K,price,N,depth]; omega
private theorem raiseTo (l : Rank.Layer Γ β)
    (lt : Pf Γ (.mem a β) 2048) (old : Hit Γ (supportAt index t θ a) 24) :
    Pf Γ (supportAt index t θ β) (2^102) := by
  let P := HF.Formula.mem a β
  have next := l.map (Joint.push Γ P)
  have v : Pf (P :: Γ) (supportAt index t θ β) (2^101) := by
    cases index
    · exact Collect.liftRank next (get List.mem_cons_self) ((old.under P).pad (by decide))
    · exact Collect.liftIndex next (get List.mem_cons_self) ((old.under P).pad (by decide))
  exact pad (v.inlineProof lt) (by decide)

private theorem withPrior (r : Ready Γ Collect.rules) (k : SupportData Γ B D η η δ)
    (pair : pairLaw n ∈ Γ) (fn : Pf Γ (functional G) 168) (o : Keyed Γ η G e t)
    (test : Pf Γ (stageTest index θ) 0) (top : CheckRank.Frame Γ θ V)
    (late : Pf Γ (.mem η θ) 0) (init : Pf Γ (.mem α θ) 24)
    (hi : Pf Γ (.mem a θ) 24) (prior : Hit Γ (supportAt index t θ a) 24)
    (sz : depth Q ≤ 430) (body : Collect.Take Γ index B D η e θ α Q d) :
    Pf Γ Q (d+2^232+2^220) := by
  refine pad (CollectBounds.bump (d:=d+2^110+2^232) k.laws top.reg init hi sz ?_) (by omega)
  intro m Δ f i z lt above next
  refine CollectBounds.collect (R:=Collect.predicate index) (σ:=two (f G) (f θ)) (d:=d+2^110)
    (by decide) (Collect.size index) (Collect.useRules (r.map i) index) (k.laws.map i)
    (k.laws.ground.equality.map i) (i _ pair) (top.map i) (pad (carry i late) (by decide)) lt
    ((depth_rename ..).le.trans sz) ?_
  intro l Ξ g j β high rise c
  have ij := Force.comp i j
  have layer := (top.map ij).below high
  have old := prior.map ij
  rw [renSupported] at old
  have th := Order.Compose.trans layer.ordinal rise (carry j next)
  have base := raiseTo layer (pad th (by decide)) old
  have inc := Order.Compose.trans layer.ordinal rise (carry j above)
  let P := HF.Formula.mem (g (f α)) β
  let Z := supportAt index (g (f t)) (g (f θ)) β
  let u := Force.comp (Joint.push Ξ P) (Joint.push _ Z)
  let all := Force.comp ij u
  rw [SetArithmetic.two_map] at c
  have cv : Collected (Z :: P :: Ξ) (predicate index) (two (g (f G)) (g (f θ)))
      (g (f η)) (g (f θ)) β := c.map u
  have cov : Covers (Z :: P :: Ξ) index (g (f B)) (g (f D)) (g (f η)) (g (f e)) (g (f θ)) β :=
    covered (k.map all) (G:=g (f G)) (carry all fn) (Collect.carryStage all test)
    (layer.map u) cv (get List.mem_cons_self) (o.map all)
  have out : Pf (Z :: P :: Ξ) (rename (g ∘ f) Q) d := body all β (carry u high) (get (.tail _ List.mem_cons_self)) cov
  rw [Line.rename_comp]
  exact pad ((out.inlineProof (extra P base)).inlineProof inc) (by omega)

end Keyed

/-- Common support for a relation obtained by dropping the history index
and including one extra pair. The retained indexed graph is functional. -/
theorem commonOfKeys (r : Ready Γ Collect.rules) (k : SupportData Γ B D η η δ)
    (pair : pairLaw n ∈ Γ) (fn : Pf Γ (functional G) 168) (ht : Pf Γ (.mem t D) 144)
    (o : Keyed Γ η G e t) : Common Γ B D η e := by
  apply Collect.toCommon k
  intro m Δ f i index θ α V test init late lev Q d sz body
  let P := andF (.mem 0 θ.succ) (supportAt index (f t).succ θ.succ 0)
  let j := added P Δ
  let ij := Force.comp i j
  have z := Collect.imageBound (k.map i) test (y:=f t) (carry i ht)
  have frame : CheckRank.Frame Δ θ V :=
    ⟨(k.map i).laws.ground,Collect.regularOf test,pad lev (by decide)⟩
  refine pad (z.elim (p:=Q) (e:=d+2^232+2^220) ?_ sz) (by omega)
  exact done (Keyed.withPrior (r.map ij) (k.map ij) (ij _ pair)
    (G:=(f G).succ) (carry ij fn) (o.map ij) (Collect.carryStage j test)
    (frame.map j) (carry j late) (carry j init) z.opened.left.pf z.opened.right
    ((depth_rename ..).le.trans sz) (body.map j))

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite.Five.Mixing
end
