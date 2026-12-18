import Q5Bounds.Q5.Lower.Frontend.CodeHeadBounds
import Q5Bounds.Q5.Lower.Frontend.CodeHeadLocal

/-! # Decoding the two checked coordinates of a forced history row -/
set_option pp.maxSteps 3000
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing.Normal
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp checkAt edge carryEdge carryValid)
open Atoms.EqLogic (eqAt memAt carryEq)
open Foundation (carryMem)
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Theory (ordinalFormula)
open Decide (carryCheck)
open private lower from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankDown
local notation "F" => GraphCollect.Assemble.Gap.Early.Index.DC.First.tr
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m}
  {p I X B V H A i x r y z j J Y : Fin n}

private theorem openChecked (E : Order.EqEnv Γ) (parent : Pf Γ (checkAt z X) 512)
    (a : Pf Γ (Atoms.EqLogic.active w p y z) 512)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ b, Pf Δ (.mem b (f X)) 24 → Pf Δ (checkAt (f y) b) 24 → Pf Δ .bot d) :
    Pf Γ .bot (max 1360 d + 48) := by
  have h := Decide.Graph.decode (w:=w) (p:=p) E parent a
  let P := andF (.mem 0 X.succ) (checkAt y.succ 0)
  have k : Order.Compose.Hit (P :: Γ.map (rename Fin.succ)) P 0 :=
    ⟨get List.mem_cons_self,by unfold P; rw [depth_and,depth,Decide.CheckSeparation.checkHeight];decide⟩
  exact h.exE (q:=.bot) (go (Order.added P Γ) 0 k.left.pf k.right.pf)
    (by have := Decide.childDepth y X; unfold Decide.childAt at this; unfold price K; omega)
    (by change 24 + 64 ≤ K; decide)

attribute [local irreducible] eqAt memAt checkAt

/-- At a refinement the delivered value has an actual ground
representative and is forced equal to the check of that very value. -/
theorem readMember (E : Order.EqEnv Γ) (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512)
    (c : Pf Γ (checkAt Y X) 512) (h : Pf Γ (memAt w p y Y) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x a, Pf Δ (Force.valid (w.map f) q) 512 → Pf Δ (edge (w.map f) q (f p)) 512 →
      Pf Δ (.mem x (f X)) 24 → Pf Δ (checkAt a x) 24 →
      Pf Δ (eqAt (w.map f) q (f y) a) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^239)) e + 208) := by
  have pp : Pf Γ (edge w p p) (2^239) := pad (ap (o.refl p) vp) (by decide)
  refine pad (Foundation.witness (w:=w) (p:=p) (q:=p) (x:=y) (y:=Y)
    (k:=max 1360 e+48) h (pad vp (by decide)) pp ?_) (by omega)
  intro m Δ f i q a vq qp act eq
  refine openChecked (w:=w.map f) (p:=q) (E.map i) (carryCheck i c) act ?_
  intro l Ξ g k x hx cx
  exact go (comp i k) (g q) x (g a) (carryValid k vq) (carryEdge k qp)
    hx cx (carryEq k eq)

/-- When the length itself is given by forced membership in the
checked ordinal, decode it first. The resulting bound on i is
independent of the representative chosen for the length. -/
theorem readIndex (E : Order.EqEnv Γ) (D : Foundation.Data Γ w)
    (o : Force.Preorder Γ w) (vp : Pf Γ (Force.valid w p) 512)
    (ord : Pf Γ (ordinalFormula I) 24) (c : Pf Γ (checkAt J I) 512)
    (hj : Pf Γ (memAt w p j J) d) (hi : Pf Γ (memAt w p i j) d)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ q x a, Pf Δ (Force.valid (w.map f) q) 512 →
      Pf Δ (edge (w.map f) q (f p)) (2^239) →
      Pf Δ (.mem x (f I)) 54 → Pf Δ (checkAt a x) 24 →
      Pf Δ (eqAt (w.map f) q (f i) a) 512 → Pf Δ .bot e) :
    Pf Γ .bot (max (max d (2^244)) e + 1100) := by
  refine pad (readMember (e:=max (max d (2^244)) e+892) E o vp c hj ?_) (by omega)
  intro m Δ f a q y b vq qp hy cb eq
  have v := carryValid a vp
  have u := D.map a
  have l := lower u v vq qp (carryMem a hi)
  have ix := Decide.transport (x:=f i) (y:=f i) (z:=f j) (t:=b)
    u vq (ap (u.here.refl q (f i)) vq) eq l
  refine pad (readMember (e:=e) (E.map a) (o.map a) vq (pad cb (by decide)) ix ?_)
    (by unfold Force.T; omega)
  intro l Θ g k r x t vr rq hx ct et
  have ak := comp a k
  have vq' := carryValid k vq
  have qp' := carryEdge k qp
  have rp := chainJoin (p:=g (f p)) (q:=g q) (u:=r)
    (o.map ak) (carryValid ak vp) vq' vr rq qp'
  have O := carry ak ord
  rw [Order.Compose.renOrd] at O
  have hy' : Pf Θ (.mem (g y) (g (f I))) 24 := carry k hy
  have hx' := Order.Compose.trans O hy' hx
  exact go ak r x t vr (pad rp (by decide)) hx' ct et

end Q5Bounds.Frontend.SetProof.HeadForcing.Normal
end
