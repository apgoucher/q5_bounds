import Q5Bounds.Q5.Lower.Frontend.CodeJointLow
import Q5Bounds.Q5.Lower.Frontend.CodeFamilyBounds

/-! # Every typed row at a coordinate lying in the low level survives the cut. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF cutF stepF coordinateF relationF dep_in dep_step dep_cut
  dep_coord dep_relation dep_con dep_fire)
open Force (Pf get ap pad carry comp)
open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Frontend.SetProof.Order.Compose
open SetArithmetic (rename two three)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {s t g r q c b x y z i u v a : Fin n}
    {Ω : List (HF.Formula 1)}
open Q5Bounds.Choice.SetForcing
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
variable {L M : Fin n}
open private Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag.useClaim from Q5Bounds.Q5.Lower.Frontend.CodeJointLowLevel
namespace Cut
variable {w j : Fin n}

private theorem layers (d₁ : Rank.Layer Γ s) (d₂ : Rank.Layer Γ u)
    (d₃ : Rank.Layer Γ v) (d₄ : Rank.Layer Γ b) (top : Rank.Layer Γ c)
    (i₁ : Pf Γ (.mem s u) 24) (i₂ : Pf Γ (.mem u v) 24)
    (i₃ : Pf Γ (.mem v b) 24) (i₄ : Pf Γ (.mem b c) 24)
    (h : Hit Γ (rowF w t j y a) 24)
    (t₁ : Pf Γ (inLevelF t s) (2^106)) (j₁ : Pf Γ (inLevelF j s) (2^106))
    (y₁ : Pf Γ (inLevelF y s) (2^106)) (a₁ : Pf Γ (inLevelF a s) (2^106)) :
    Pf Γ (inLevelF w c) (2^116) := by
  let P := andF (VonNeumannArithmetic.ordered t.succ.succ j.succ.succ 1)
    (andF (VonNeumannArithmetic.ordered y.succ.succ a.succ.succ 0) (VonNeumannArithmetic.ordered 1 0 w.succ.succ))
  have hit : Hit Γ (ex (ex P)) 24 := h
  have f := comp (added (ex P) Γ) (added P _)
  have h' := hit.opened.opened
  have left := Rank.pairRank (d₁.map f) (d₂.map f) (d₃.map f)
    (carry f i₁) (carry f i₂) (h'.left.pad (by decide))
    (Rank.carryIn (σ:=Fin.succ ∘ Fin.succ) f t₁) (Rank.carryIn (σ:=Fin.succ ∘ Fin.succ) f j₁)
  have right := Rank.pairRank (d₁.map f) (d₂.map f) (d₃.map f)
    (carry f i₁) (carry f i₂) h'.right.left (Rank.carryIn (σ:=Fin.succ ∘ Fin.succ) f y₁) (Rank.carryIn (σ:=Fin.succ ∘ Fin.succ) f a₁)
  have out := Rank.pairRank (d₃.map f) (d₄.map f) (top.map f)
    (carry f i₃) (carry f i₄) h'.right.right left right
  apply pad (d:=max 24 (2^114)+48) _ (by decide)
  refine hit.elim (e:=2^114) ?_ (small (dep_in ..))
  rw [renIn]
  apply Goal.raise (d:=max 0 (2^112)+48) _ (by decide)
  refine hit.opened.elim (e:=2^112) ?_
  rw [renIn]
  exact (done out).raise (by decide)

private theorem sized (k : Cut Γ q c L r) (step : Rank.Steps Γ x b 4)
    (l : Pf Γ (.mem b c) 24) (bt : Pf Γ (bounded t x) 24)
    (h : Hit Γ (typed w t j y a) 0) :
    Pf Γ (.mem w L) (2^120) := by
  cases step with
  | next three i₃ d₄ =>
    cases three with
    | next two i₂ d₃ =>
      cases two with
      | next one i₁ d₂ =>
        cases one with
        | next zero first d₁ =>
          cases zero
          have t₁ := fromLower d₁.ground d₁.ordinal d₁.existsLevel (lowerOfBound first bt)
          have j₁ := Decide.NameChild.down d₁.ground d₁.ordinal t₁ h.right.right.left.pf
          have ct := h.right.left
          rw [coordinateF,Line.rename_and] at ct
          have rt : Hit Γ (regularF t) 72 := ct.left
          rw [regularF,GraphKit.Orders.regular,Line.rename_and] at rt
          have z := size (0 : Fin (n+1))
          have atLevel : ∀ {s : Fin n}, Rank.Layer Γ s → Hit Γ (claim s) (2^101+2) := by
            intro s _
            have h₀ := (Hit.mk k.incl (by rw [depth]; omega)).atSlot s
            rw [renClaim] at h₀
            exact h₀
          have l₁ := atLevel d₁
          have y₁ := ((((Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag.useClaim l₁ t y).ap d₁.ordinal).ap rt.left.pf).ap t₁).ap
            h.right.right.right.left.pf
          have a₁ := ((((Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag.useClaim l₁ t a).ap d₁.ordinal).ap rt.left.pf).ap t₁).ap
            h.right.right.right.right.pf
          have out := layers d₁ d₂ d₃ d₄ k.low.layer i₁ i₂ i₃ l h.left
            (pad t₁ (by decide)) (pad j₁ (by decide)) (pad y₁.pf (by decide)) (pad a₁.pf (by decide))
          exact pad (memOfIn k.low.layer.unif k.low.lev out) (by decide)

private theorem typedRank (k : Cut Γ q c L r) (ti : Pf Γ (inLevelF t c) (2^103))
    (h : Hit Γ (typed w t j y a) 0) :
    Pf Γ (inLevelF w c) (2^124) := by
  let U := andF (.mem 0 c.succ) (bounded t.succ 0)
  have l := Hit.mk (lowerOfIn k.low.layer.unif ti) (small (lowerDepth ..))
  have u := added U Γ
  have z : Pf Γ (.mem w L) (2^103+128+(2^120+48*4)+48) := by
    apply pad (d:=max (max (2^100+3) (2^103)+128) (2^120+48*4)+48) _ (by decide)
    refine l.elim (e:=2^120+48*4) ?_ (of_decide_eq_true rfl)
    apply done
    apply (k.low.map u).room Rank.Steps.nil l.opened.left.pf w.succ 4
    intro m Δ f ext _ b steps i
    have bt := carry ext l.opened.right.pf
    rw [renBounded] at bt
    have row := h.map (comp u ext)
    simp only [typed,Line.rename_and,renRow,renCoord,rename,renIn] at row
    exact sized (k.map (comp u ext)) steps i bt row
  exact pad (inOfMem k.low.lev z) (by decide)

open private Q5Bounds.Frontend.SetProof.Order.Compose.readType from Q5Bounds.Q5.Lower.Frontend.CodeComposeTyped
open private Q5Bounds.Frontend.SetProof.Order.Compose.moveFire from Q5Bounds.Q5.Lower.Frontend.CodeComposeFire

private theorem fromType (k : Cut Γ q c L r) (rq : Hit Γ (Order.Compose.raw q) 72)
    (ti : Pf Γ (inLevelF t c) (2^102)) (h : Hit Γ (rowF w t j y a) 24)
    (i : Pf Γ (.mem w q) 24) : Pf Γ (inLevelF w c) (2^124+291) := by
  apply Q5Bounds.Frontend.SetProof.Order.Compose.readType (d:=2^124) (rq.typeAt i) (small (dep_in w c))
  intro m Δ f ext u j₀ y₀ v typed
  have r := k.map ext
  have e := r.low.ground.equality
  have s := rowIndex (c:=f t) (i:=f j) (y:=f y) (a:=f a) e (h.map ext) typed.left
  have z := memOfIn r.low.layer.unif r.low.lev (Rank.carryIn ext ti)
  have l := ap (e.mem s (e.refl (f L))) z
  rw [renIn]
  exact typedRank r (pad (inOfMem r.low.lev l) (by decide)) typed

private theorem fromHas (k : Cut Γ q c L r) (rq : Hit Γ (Order.Compose.raw q) 72)
    (ti : Pf Γ (inLevelF t c) (2^102)) (i : Hit Γ (hasF q t j y a) 24) :
    Pf Γ (hasF r t j y a) (2^124+400) := by
  let P := andF (.mem 0 q.succ) (rowF 0 t.succ j.succ y.succ a.succ)
  have f := added P Γ
  have l := k.map f
  have t₀ := l.fromType (rq.shiftRaw f) (Rank.carryIn f ti) i.opened.right i.opened.left.pf
  have z := l.desc.put (pad i.opened.left.pf (by decide : 24 ≤ 2^124+291)) t₀
  refine i.elim (p:=hasF r t j y a) (e:=2^124+352) ?_ (of_decide_eq_true rfl)
  rw [renHas]
  apply Goal.witness (P:=andF (.mem 0 r.succ.succ)
    (rowF 0 t.succ.succ j.succ.succ y.succ.succ a.succ.succ)) 0
  rw [Line.rename_and,renRow]
  exact (done z).leftRight (done i.opened.right.pf)

theorem survives (k : Cut Γ q c L r) (rq : Hit Γ (Order.Compose.raw q) 72)
    (ti : Pf Γ (inLevelF t c) (2^102)) (h : Pf Γ (fires g q t s i y) d) :
    Pf Γ (fires g r t s i y) (max d (2^124+400)+108) := by
  apply Q5Bounds.Frontend.SetProof.Order.Compose.moveFire (e:=2^124+400) h
  intro m Δ f ext b has
  exact (k.map ext).fromHas (rq.shiftRaw ext) (Rank.carryIn ext ti) has

/-! ## Coverage of a low label by the restricted condition -/

private theorem identity (a : Cut Γ q c L r) (sm : Pf Γ (.mem s L) 512) :
    Pf Γ (cutF s c s) (2^101) := by
  let p := HF.Formula.mem 0 s.succ
  let P := Compose.belongs 0 s.succ c.succ
  have f := added p Γ
  have k := a.low.map f
  have i : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have j := Decide.NameChild.down k.ground (ordOfReg k.reg) (inOfMem k.lev (carry f sm)) i
  have h : Hit (P :: Γ.map (rename Fin.succ)) P 0 := by
    have u := dep_in 0 c.succ
    exact ⟨get List.mem_cons_self,by simp only [P,Compose.belongs,depth_and,depth]; omega⟩
  have out := (((done i).leftRight (done j)).imp.leftRight (done h.left.pf).imp).all
  exact pad (out (small (dep_cut s c s))) (by decide)

private theorem transfer (a : Cut Γ q c L r) (l : Cut Γ s c L s)
    (h : Pf Γ (stepF g b q s) 0) (m : Pf Γ (.mem t b) 0)
    (ct : Pf Γ (coordinateF t) 0) (k : Pf Γ (Order.Compose.test g r t u) 0)
    (p : Pf Γ (fires g s t u i y) 0) : Pf Γ (fires g r t u i y) (2^128) := by
  have low := l.fireLow p
  have k' := a.trigger ct low k
  have e := evalAt h m ct k'
  have z := (Hit.mk e (small (dep_con ..))).atSlot i
  rw [rename] at z
  have w := z.atSlot y
  simp only [Line.rename_and,rename,renFire] at w
  have full := w.right.ap p
  exact pad (a.survives (unpack h).right.right.left low full.pf) (by decide)

private theorem coverage (a : Cut Γ q c L r) (l : Cut Γ s c L s)
    (h : Pf Γ (stepF g b q s) 0) (rr : Pf Γ (stepF g b r r) (2^105+86))
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0) (k : Pf Γ (Order.Compose.test g r t u) 0) :
    Pf Γ (consistentF g r s t u) (2^130) := by
  let P := fires g.succ.succ s.succ.succ t.succ.succ u.succ.succ 1 0
  have f := comp (comp (up Γ) (up _)) (Force.addContext _ P)
  have v := carry f ct
  have w := carry f k
  rw [renCoord] at v
  rw [Order.Compose.renTest] at w
  have right := (a.map f).transfer (l.map f) (stepCarry f h) (carry f m) v w
    (i:=1) (y:=0) (get List.mem_cons_self)
  have e := evalAt rr m ct k
  have left := (Hit.mk e (small (dep_con ..))).fresh.fresh.left
  exact pad (((done left.pf).leftRight (done right).imp).all.all
    (small (dep_con g r s t u))) (by decide)

private theorem lifts (a : Cut Γ q c L r) (l : Cut Γ s c L s)
    (h : Pf Γ (stepF g b q s) 0) (rr : Pf Γ (stepF g b r r) (2^105+86)) :
    Pf Γ (stepF g b r s) (2^130+86) := by
  refine build (d:=2^130) (pad (unpack rr).left.pf (by decide))
    (pad (unpack h).right.left.pf (by decide))
    (pad (rawCut a.desc (unpack h).right.right.left) (by decide)) ?_
  intro m Δ f j t u i ct k
  exact (a.map j).coverage (l.map j) (stepCarry j h) (stepCarry j rr) i ct k

theorem restrictStep (a : Cut Γ q c L r) (hi : Decide.CheckRank.Frame Γ b M)
    (lt : Pf Γ (.mem c b) 24) (sm : Pf Γ (.mem s L) 512) (h : Pf Γ (stepF g b q s) 0) :
    Pf Γ (stepF g b r s) (2^132) := by
  let P := cutF s c s
  let Q := stepF g b q q
  have f := Force.addContext Γ P
  have j := Force.addContext (P :: Γ) Q
  have l : Cut (P :: Γ) s c L s :=
    ⟨a.low.map f,⟨get List.mem_cons_self,small (dep_cut ..)⟩,Order.extra P a.incl⟩
  have z := a.map (comp f j)
  have rr := (z.both (hi.map (comp f j)) (Order.extra Q (Order.extra P lt))
    (g:=g) (get List.mem_cons_self)).2
  have out := z.lifts (l.map j) (Order.extra Q (Order.extra P h)) rr
  exact pad ((out.inlineProof (Order.extra P (stepSelf h))).inlineProof (a.identity sm)) (by decide)

end Cut
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.LowTag
end
