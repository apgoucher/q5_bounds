import Q5Bounds.Q5.Lower.Frontend.CodeSearchNoCycleStep

/-! # A single ordinary induction for forced membership asymmetry

The same ordinary input works throughout extensions of the setup site.
Once both forced memberships have been brought to the lower condition,
the conclusion is an instance of the ground assertion for that condition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.NoCycle
open Q5Bounds.Q5.Lower
open LaverWA0
open CodeInduction
open Force Foundation Foundation.AtomicInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Atoms.EqLogic (memAt eqAt renMem keep)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z : Fin n} {f : Fin n → Fin m}

open Foundation.Chain (atomic ordinaryInput twice atomicProof)
open Decide (belowI forallI)
open Line.Ground (inductionF depth_induction)

def all (w : Site n) := HF.Formula.all (predicate.test (w.map Fin.succ) 0)

theorem induct (a : Foundation.Data Γ w) (h : Pf Γ (instanceFor predicate w) (2^243)) :
    Pf Γ (all w) (2^248+191) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=childIH predicate (w.map Fin.succ) 0)
  have u := step (a.map i) (get List.mem_cons_self)
  have s : Pf Γ (progressFor predicate w) (2^248+190) := by
    have v := predicate.small (w.map Fin.succ) 0
    have b := ihDepth predicate (w.map Fin.succ) 0
    apply u.impI.allI.enlarge _ le_rfl
    simp only [price,depth,K]
    omega
  exact ap h s

theorem carryAll (i : Force.extend f Γ Δ) (h : Pf Γ (all w) d) :
    Pf Δ (all (w.map f)) d := by
  have t := carry i h
  rw [all,rename,predicate.move] at t
  exact t

theorem atPoint (h : Pf Γ (all w) (2^248+191)) (p x y : Fin n) :
    Pf Γ (pair w p x y) (2^248+197) := by
  have v := predicate.small (w.map Fin.succ) 0
  have j := (h.allE x).enlarge
    (max_le le_rfl (Atoms.Mem.cap (Nat.succ_le_succ v) (by decide))) le_rfl
  rw [predicate.move] at j
  exact specialize j p y

theorem lowerConflict (a : Foundation.Data Γ w) (h : Pf Γ (all w) (2^248+191))
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (l : Pf Γ (edge w q p) 512) (xy : Pf Γ (memAt w p x y) 512)
    (yx : Pf Γ (memAt w q y x) 512) : Pf Γ .bot (2^248+200) :=
  ap (ap (ap (atPoint h q y x) vq) (descend a vp vq l xy)) yx

theorem forced (a : Foundation.Data Γ w) (h : Pf Γ (all w) (2^248+191)) :
    AtEach Γ w AddAdvance.noCycle (72*T) := by
  intro k Θ g j t _
  apply pad (forallI (u:=.all (.imp (.mem 1 0) (N (.mem 0 1)))) (d:=2^248+226)
    (by decide) ?_) (by decide)
  intro r Λ e b x _
  refine forallI (u:=.imp (.mem 1 0) (N (.mem 0 1))) (d:=2^248+220) (by decide) ?_
  intro l Ξ u c y _
  refine belowI (a:=.mem 1 0) (b:=N (.mem 0 1)) (d:=2^248+210) (by decide) ?_
  intro s Ψ v k' p vp _ xy
  refine belowI (a:=.mem 0 1) (b:=.bot) (d:=2^248+200) (by decide) ?_
  intro m Δ f i q vq lq yx
  let w' := ((((w.map g).map e).map u).map v).map f
  have m₁ := Force.comp (Force.comp (Force.comp (Force.comp j b) c) k') i
  have m₂ : Foundation.Data Δ w' := a.map m₁
  have m₃ : Pf Δ (all w') (2^248+191) := carryAll (f:=f ∘ v ∘ u ∘ e ∘ g) m₁ h
  have prev : Pf Ψ (memAt ((((w.map g).map e).map u).map v) p (v (u x)) (v y)) 512 := xy
  have l := carryValid i vp
  have old := carryMem i prev
  have last : Pf Δ (memAt w' q (f (v y)) (f (v (u x)))) 512 := yx
  have no := lowerConflict m₂ m₃ l vq lq old last
  exact no

def ax := Foundation.close (inductionF (Chain.box (Chain.box (atomic predicate progressSite))))

theorem size : depth (atomic predicate progressSite) ≤ 2^250 :=
  (predicate.small _ _).trans (by decide)

variable {Ω : List (HF.Formula 1)}
def augment (Ω : List (HF.Formula 1)) := closedAtInput ax :: Ω

theorem insert (b : Background Ω) : Background (augment Ω) :=
  b.consClosed (ordinary _ (by decide : 12 ≤ 32) (twice size)) le_rfl le_rfl

theorem atSite (h : closedAtInput ax ∈ Ω) :
    AtEach (site Ω) progressSite AddAdvance.noCycle (72*T) := by
  have r := checks Ω
  apply forced r.data
  apply induct r.data
  apply atomicProof predicate r.eq
  refine reopen ?_ (by decide) (extraAt h)
  rw [depth_induction]
  exact Nat.le_trans (Nat.add_le_add_right (twice size) 5) (by decide)

theorem fromInput (h : closedAtInput ax ∈ Ω) :
    AtEach (site (input Ω)) progressSite AddAdvance.noCycle (72*T) :=
  atSite (.tail _ (.tail _ (.tail _ (.tail _ h))))

theorem ready (Ω : List (HF.Formula 1)) :
    AtEach (site (input (augment Ω))) progressSite AddAdvance.noCycle (72*T) :=
  fromInput List.mem_cons_self

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.NoCycle
end
