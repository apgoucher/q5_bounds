import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetrySide
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryCodes
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPush
import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryPull
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitInduction

/-! # The image of an arbitrary equality certificate

The old certificate is obtained by opening equality. The graph of
images is then constructed by one instance of Separation on the upper
level. Its root goes forward by pairing. For a general triple of the
new graph, recover a source triple, apply the original certificate
and transport the two sides independently. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open Atoms.Equation (cert good side sides)
open Atoms.EqLogic (eqAt eqDepth renEq)
open GraphKit (depth)
open SetArithmetic (rename)
variable {n m r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q x y a b B M g G F H : Fin n}

theorem preserved (k : Side Γ w M F H) (e : Order.EqEnv Γ)
    (img : Pf Γ (describe M g F H G) 0) (ok : Pf Γ (good w g) 24) :
    Pf Γ (good w G) (31*T+100) := by
  apply goodOfTriples
  intro m Δ f i u v z t
  refine pull (e.map i) (carried img i) t ?_
    ((Atoms.Equation.sidesDepth ..).trans (by decide))
  intro l Θ j s a b c old cp cx cy
  rw [renSides]
  have l := comp i s
  have u := Atoms.Equation.carryGood l ok
  have h := Side.twice (Side.map k l) (carried img l) u old cp cx cy
  exact h

/-- Data at the root of the image graph. No hypothesis on source
certificates is part of this input. -/
structure Match (Γ : List (HF.Formula n)) (w : Site n) (B M F H p x y q a b : Fin n) : Prop where
  frame : CheckRank.Frame Γ B M
  pair : Order.pairLaw n ∈ Γ
  zero : Pf Γ (ex (empty 0)) 512
  closed : Order.closed n law ∈ Γ
  move : Side Γ w M F H
  condition : Pf Γ (entry F p q) (2^225)
  first : Pf Γ (entry H x a) (2^225)
  second : Pf Γ (entry H y b) (2^225)
  lowQ : Pf Γ (.mem q M) (2^120)
  lowA : Pf Γ (.mem a M) (2^120)
  lowB : Pf Γ (.mem b M) (2^120)

theorem Match.map (h : Match Γ w B M F H p x y q a b) (i : Force.extend f Γ Δ) :
    Match Δ (w.map f) (f B) (f M) (f F) (f H) (f p) (f x) (f y) (f q) (f a) (f b) :=
  ⟨h.frame.map i, Graph.carryPair i h.pair, carry i h.zero,
    DecoderArithmetic.Values.closedMap i h.closed, Side.map h.move i, carry i h.condition,
    carry i h.first, carry i h.second, carry i h.lowQ, carry i h.lowA, carry i h.lowB⟩

theorem Match.root (h : Match Γ w B M F H p x y q a b)
    (img : Pf Γ (describe M g F H G) 0) (t : Pf Γ (tripleF g p x y) 24) :
    Pf Γ (tripleF G q a b) (2^227) := by
  refine codes h.frame h.pair h.zero h.lowQ h.lowA h.lowB (of_decide_eq_true rfl) ?_
  intro m Δ f i k z inner outer r
  rw [Order.Compose.renTriple]
  have h' := h.map i
  exact push (carried img i) (carry i t) h'.condition h'.first h'.second inner outer r

private theorem Match.fromCert (h : Match Γ w B M F H p x y q a b)
    (u : Pf Γ (cert w g p x y) 0) : Pf Γ (eqAt w q a b) (31*T+200) := by
  have v := reopen h.closed M g F H
  have s : depth (ex (describe M.succ g.succ F.succ H.succ 0)) ≤ 256 := by
    rw [GraphKit.depth_ex,describeDepth]; decide
  apply pad (Atoms.Equation.openOne (e:=31*T+136) v s
    ((eqDepth w q a b).trans (by decide)) ?_) (by decide)
  intro Δ i img
  rw [renEq]
  have h' := h.map i
  have t : Pf Δ (cert (w.map Fin.succ) g.succ p.succ x.succ y.succ) 0 := carry i u
  have k := Atoms.Mem.cap (Atoms.Equation.certDepth (w.map Fin.succ) g.succ p.succ
    x.succ y.succ) (by decide)
  have ok := preserved h'.move h'.frame.ground.equality img (t.left k)
  exact Atoms.Equation.certify ok (h'.root img (t.right k))

theorem Match.equality (h : Match Γ w B M F H p x y q a b) :
    Pf Γ ((eqAt w p x y).imp (eqAt w q a b)) (32*T) := by
  let A := eqAt w p x y
  have i := addContext Γ A
  have u : Pf (A :: Γ) (eqAt w p x y) 0 := get List.mem_cons_self
  have t := eqDepth w p x y
  have s := eqDepth w q a b
  rw [Atoms.Equation.eqShape] at t u
  apply (Atoms.Equation.openOne (e:=31*T+200) (q:=eqAt w q a b) u
    (t.trans (by decide)) (s.trans (by decide)) ?_).impI.enlarge _ (by decide)
  · intro Δ j old
    rw [renEq]
    exact (h.map (comp i j)).fromCert old
  · change max K (price ((eqAt w p x y).imp (eqAt w q a b))) ≤ K
    have l := eqDepth w p x y
    rw [price,depth]; unfold K; omega

theorem Match.slots {σ τ : Fin r → Fin n} {i j : Fin r}
    (h : Match Γ w B M F H p (σ i) (σ j) q (τ i) (τ j)) :
    Pf Γ ((tr w p σ (.eq i j)).imp (tr w q τ (.eq i j))) (32*T) := by
  have a := h.equality
  unfold eqAt tr at a
  unfold tr
  exact a

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
