import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderVary
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnaryAll
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnarySome

/-! # Comparing two formulae at a common bound value -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Lift
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get carry extra)
open MP (sat satMap satDepth)
open Propositional (law lawSize)
open HistoryAgreement.Graph (Ground within)
open Row.Rejection (onStacks onStacksSize onStacksMap liveStack vary)
open Rejection.Gate (atSomeStack atSomeStackSize atSomeStackMap)
open Rejection.Trail (Fits done)
open DecoderLookup (orderedDepth)
open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open private Row.Rejection.chooseStack from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {T N z x y U D a b s t h v w u : Fin n}

def Under (Γ : List (HF.Formula n)) (U D s t x y : Fin n) (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ h v w, Pf Δ (.mem h (f U)) 0 → Pf Δ (ordered h (f s) v) 0 →
      Pf Δ (ordered h (f t) w) 0 → Pf Δ (.mem v (f U)) 8192 → Pf Δ (.mem w (f U)) 8192 →
      Pf Δ (law (sat (f U) (f D) (f x) v) (sat (f U) (f D) (f y) w)) d

private theorem satLawSize (U D x y s t : Fin n) :
    depth (law (sat U D x s) (sat U D y t)) ≤ 814 :=
  lawSize (by rw [satDepth]; decide) (by rw [satDepth]; decide)

theorem Under.map (p : Under Γ U D s t x y d) (e : Force.extend f Γ Δ) :
    Under Δ (f U) (f D) (f s) (f t) (f x) (f y) d := fun k => p (Force.comp e k)

theorem Under.symm (p : Under Γ U D s t x y d) :
    Under Γ U D t s y x (d+48) := by
  intro m Δ f e h v w l r q mv mw
  have a := p e h w v l q r mw mv
  have k := fit ((satLawSize (f U) (f D) (f x) (f y) w v).trans (by decide))
  exact pad ((a.right k).andI (a.left k) (fit ((satLawSize ..).trans (by decide)))) (by omega)

theorem allE (p : Pf Γ (onStacks U D x s) 0)
    (member : Pf Γ (.mem h U) 0) (o : Pf Γ (ordered h s v) 0) :
    Pf Γ (sat U D x v) 6 := by
  have g := (p.allE h).enlarge (max_le le_rfl (fit ((onStacksSize ..).trans (by decide)))) le_rfl
  rw [rename,rename,rename,rename,Order.renameOrdered,satMap] at g
  have i := ((ap g member).allE v).enlarge (max_le le_rfl (fit (by
    simp only [depth,orderedDepth,satDepth]
    decide))) le_rfl
  rw [rename,Order.renameOrdered,satMap] at i
  exact ap i o

private theorem choose (G : Ground Γ U) (live : Pf Γ (.mem t U) 8192)
    (l : Pf Γ (.mem h U) 0) {Q : HF.Formula n} (sm : depth Q ≤ 500)
    (go : ∀ {Δ : List (HF.Formula (n+1))}, Force.extend Fin.succ Γ Δ →
      Pf Δ (ordered h.succ t.succ 0) 0 → Pf Δ (.mem 0 U.succ) 8192 →
      Pf Δ (rename Fin.succ Q) d) :
    Pf Γ Q (d+8400) := by
  have a := Row.Rejection.chooseStack G live l
  refine pad (takeBoth (d:=d) (Q:=Q) a (by
    simp only [depth_ex,depth_and,depth,orderedDepth]
    decide) (by omega) ?_) (by omega)
  intro Δ e l o
  exact go e o (pad l (by decide))

theorem allForward (G : Ground Γ U) (ls : Pf Γ (.mem s U) 8192)
    (lt : Pf Γ (.mem t U) 8192) (p : Under Γ U D s t x y d)
    (q : Pf Γ (onStacks U D x s) 0) : Pf Γ (onStacks U D y t) (d+18000) := by
  refine pad (vary (d:=d+8500) G lt ?_) (by omega)
  intro m Δ f e h w l o mw
  refine pad (choose (d:=d+25) (Q:=sat (f U) (f D) (f y) w) (G.map e)
    (carry e ls) l (by rw [satDepth]; decide) ?_) (by omega)
  intro Θ j r mv
  have i := Force.comp e j
  have b := carry j o
  rw [Order.renameOrdered] at b
  have g := p i h.succ 0 w.succ (carry j l) r b mv (carry j mw)
  have z := carry i q
  rw [onStacksMap] at z
  rw [satMap]
  have good := allE z (carry j l) r
  exact pad (ap (g.left (fit ((satLawSize ..).trans (by decide)))) good) (by omega)

theorem someIntro (l : Pf Γ (.mem h U) 0) (o : Pf Γ (ordered h t v) 0)
    (p : Pf Γ (sat U D y v) d) : Pf Γ (atSomeStack U D y t) (d+72) := by
  have r : Fits Γ (atSomeStack U D y t) (d+72) := by
    unfold atSomeStack
    apply Fits.some h
    rw [Line.rename_and,rename,Line.rename_ex,Line.rename_and,Order.renameOrdered,satMap]
    refine ((done l).and (e:=max 0 d + 24 + 12) ?_).pad (by omega)
    apply Fits.some v
    rw [Line.rename_and,Order.renameOrdered,satMap]
    exact (done o).and (done p)
  exact r ((atSomeStackSize ..).trans (by decide))

private theorem goSome (G : Ground Γ U) (ls : Pf Γ (.mem s U) 8192)
    (lt : Pf Γ (.mem t U) 8192) (p : Under Γ U D s t x y d)
    (l : Pf Γ (.mem h U) 0) (o : Pf Γ (ordered h s v) 0)
    (source : Pf Γ (sat U D x v) 0) : Pf Γ (atSomeStack U D y t) (d+18000) := by
  have lv := liveStack G ls l o
  let X := HF.Formula.mem v U
  have j := Force.addContext Γ X
  have z : Pf (X :: Γ) (atSomeStack U D y t) (d+8500) := by
    refine pad (choose (d:=d+25+72) (G.map j) (extra X lt) (extra X l)
      (atSomeStackSize ..) ?_) (by omega)
    intro Θ e k mw
    have r := carry (Force.comp j e) o
    rw [Order.renameOrdered] at r
    have w := carry (Force.comp j e) source
    rw [satMap] at w
    have m : Pf Θ (.mem v.succ U.succ) 8192 := carry e (get (p:=X) List.mem_cons_self)
    have law' := p (Force.comp j e) h.succ v.succ 0 (carry (Force.comp j e) l) r k m mw
    have out := ap (law'.left (fit ((satLawSize ..).trans (by decide)))) w
    rw [atSomeStackMap]
    exact someIntro (carry (Force.comp j e) l) k out
  exact pad (z.inlineProof lv) (by omega)

theorem someForward (G : Ground Γ U) (ls : Pf Γ (.mem s U) 8192)
    (lt : Pf Γ (.mem t U) 8192) (p : Under Γ U D s t x y d)
    (q : Pf Γ (atSomeStack U D x s) 0) : Pf Γ (atSomeStack U D y t) (d+18300) := by
  refine pad (takeBoth (Q:=atSomeStack U D y t) (d:=0+(d+18000)+100) q
    ((atSomeStackSize ..).trans (by decide))
    ((atSomeStackSize ..).trans (by decide)) ?_) (by omega)
  intro Δ j l o
  rw [atSomeStackMap]
  refine takeBoth (d:=d+18000) o (by
    simp only [depth_ex,depth_and,orderedDepth,satDepth]
    decide) ((atSomeStackSize ..).trans (by decide)) ?_
  intro Θ e order w
  have r := Force.comp j e
  rw [atSomeStackMap]
  exact goSome (h:=Fin.succ (0 : Fin (n+1))) (v:=0) (G.map r) (carry r ls) (carry r lt)
    (p.map r) (carry e l) order w

end Q5Bounds.Frontend.SetProof.Row.Unary.Alignment.Lift
end
