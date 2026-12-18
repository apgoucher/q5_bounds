import Q5Bounds.Q5.Lower.Frontend.CodeSetupFacts

/-! # A ground set is empty iff its check is forced empty

If the set has a member, the parent graph supplies that member's check.
Its active occurrence makes it a legitimate argument to the forced
emptiness statement. This works without induction on a ground number. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Zero
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open Force Decide
open Decide.Numericity (CheckRules)
open Atoms.EqLogic (memAt activeDepth)
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof
open private Decide.readMem from Q5Bounds.Q5.Lower.Frontend.CodeNumericCheck
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x y a b : Fin n} {τ : Fin 1 → Fin n}

attribute [local irreducible] Force.tr checkAt

private theorem rule (r : CheckRules Γ w) (c : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (named w (τ 0)) 512)
    (h : Pf Γ (tr w p τ (empty 0)) 512) (s : Pf Γ (child w p y (τ 0)) J) :
    Pf Γ .bot (H+30) := by
  let D := child w p y (τ 0) :: Γ
  have i := addContext Γ (child w p y (τ 0))
  have z : Pf D (child w p y (τ 0)) 512 := get List.mem_cons_self
  have name : Pf D (named w y) H := c i p (τ 0) y (carryValid i v) (carry i l) z
  have u := Force.allE (u:=N (.mem 0 (1 : Fin 2))) (of_decide_eq_true rfl)
    (Order.extra (child w p y (τ 0)) h) name
  have m := childMember (r.map i).data (carryValid i v) z
  have t : Pf D (tr w p (Fin.cases y τ) (.mem 0 1)) (T+24) := by
    rw [Decide.readMem]
    exact pad m (by decide)
  have link := Force.self (r.map i).data.order (pad (carryValid i v) (by decide))
  have bad : Pf D .bot (H+20) := by
    have b := Force.mp (e:=T+24) (of_decide_eq_true rfl) u
      (pad (carryValid i v) (by decide)) (pad link (by decide)) t
    unfold tr at b
    exact pad b (by decide)
  apply (s.cut bad).enlarge _ (by decide)
  have := activeDepth w p y (τ 0)
  simp only [child,price,depth,K]; omega

private theorem excludeMember (r : CheckRules Γ w) (c : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (named w (τ 0)) 512)
    (h : Pf Γ (tr w p τ (empty 0)) 512) (chk : Pf Γ (checkAt (τ 0) a) 512)
    (mem : Pf Γ (.mem b a) 512) : Pf Γ .bot (H+130) := by
  apply pad (Decide.Graph.withContribution (q:=.bot) (d:=H+30) chk mem
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f i y cy _
  have s := r.realise i (f p) (f (τ 0)) (f a) (f b) y (carryValid i v)
    (carryCheck i chk) (carry i mem) cy
  exact rule (τ:=f ∘ τ) (r.map i) (c.map i) (carryValid i v) (carry i l) (carryTr i h) s

private theorem descend (r : CheckRules Γ w) (c : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) 512) (l : Pf Γ (named w (τ 0)) 512)
    (h : Pf Γ (tr w p τ (empty 0)) 512) (chk : Pf Γ (checkAt (τ 0) a) 512) :
    Pf Γ (empty a) (H+140) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=.mem 0 a.succ)
  have b := excludeMember (b:=0) (a:=a.succ) (τ:=Fin.succ ∘ τ) (r.map i) (c.map i) (carryValid i v) (carry i l)
    (carryTr i h) (carryCheck i chk) (get List.mem_cons_self)
  exact b.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

private theorem ascend (r : CheckRules Γ w) (τ : Fin 1 → Fin n) (p : Fin n)
    (z : Pf Γ (empty a) 256) (chk : Pf Γ (checkAt (τ 0) a) 512) :
    Pf Γ (tr w p τ (empty 0)) (H+200) := by
  change Pf Γ (tr w p τ (rename (fun _ : Fin 3 => 0) (empty 0))) _
  rw [Force.trRename]
  exact forceEmpty _ r.data p (emptyCheck (Decide.children r.eq w) chk z)

private theorem compare (r : CheckRules Γ w) (c : NameClosure Γ w)
    (v : Pf Γ (Force.valid w p) T) (l : Pf Γ (named w (τ 0)) T)
    (chk : Pf Γ (checkAt (τ 0) a) T) :
    Pf Γ ((empty a).imp (tr w p τ (empty 0))) (H+256) ∧
    Pf Γ ((tr w p τ (empty 0)).imp (empty a)) (H+256) := by
  let u := tr w p τ (empty 0)
  let q := checkAt (τ 0) a
  have t := lowTr w p τ (a:=empty 0) (of_decide_eq_true rfl)
  have b := checkDepth (τ 0) a
  have e : depth (empty a) ≤ 8 := of_decide_eq_true rfl
  constructor
  · have i : Force.extend id Γ (empty a :: q :: Γ) :=
      Atoms.EqLogic.keep fun _ i => .tail _ (.tail _ i)
    have z : Pf (empty a :: q :: Γ) u (H+200) := ascend (a:=a) (r.map i) τ p
      (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    apply (chk.cut z.impI).enlarge _ (by decide)
    change depth q ≤ 430 at b
    change depth u ≤ 2^248 at t
    simp only [price,depth,K,q] at b ⊢; omega
  · let D := u :: q :: named w (τ 0) :: Force.valid w p :: Γ
    have i : Force.extend id Γ D :=
      Atoms.EqLogic.keep fun _ i => .tail _ (.tail _ (.tail _ (.tail _ i)))
    have z : Pf D (empty a) (H+140) := descend (p:=p) (τ:=τ) (r.map i) (c.map i)
      (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
      (get (.tail _ (.tail _ List.mem_cons_self))) (get List.mem_cons_self)
      (get (.tail _ List.mem_cons_self))
    apply (((z.impI.impI.impI.impI.mp v).mp l).mp chk).enlarge _ (by decide)
    change depth u ≤ 2^248 at t
    change depth q ≤ 430 at b
    simp only [price,depth,Force.valid,named,K]; omega

theorem run (r : CheckRules Γ w) (c : NameClosure Γ w) :
    Agrees Γ w ArithmeticPath.canonical.zero := by
  intro _ m Δ f i p σ τ v a
  obtain ⟨up,dn⟩ := compare (τ:=τ) (r.map i) (c.map i) v (a.live 0) (a.check 0)
  constructor
  · exact pad up (by decide)
  · exact pad dn (by decide)

theorem setup {Ω : List (HF.Formula 1)} (i : Atoms.Equation.Instances Ω) :
    Agrees (atSite (setupTheory Ω)) progressSite ArithmeticPath.canonical.zero :=
  run (setupChecks i (setupFamily Ω)) (NameClosure.atSite (orderInputs Ω))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Zero
end
