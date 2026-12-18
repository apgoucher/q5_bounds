import Q5Bounds.Q5.Lower.Frontend.CodeFoundationDensity
import Q5Bounds.Q5.Lower.Frontend.CodeSetProgress

/-! # Deriving the ground induction step from progressivity -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit (depth depth_rename depth_and)
open Force (Pf K T B Site valid named edge tr N Laws ap pad get carry carryTr carryValid carryEdge comp)
open Atoms.EqLogic (eqAt memAt renEq renMem carryEq carryActive Expansion)
open Line.Ground (beforeF progressiveF inductionF invariantF)
variable {r n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {σ : Fin r → Fin n} {φ : HF.Formula (r+1)}
  {x y p q z b s : Fin n}

open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

private theorem skipName {y : Fin n} :
    (Fin.succ ∘ Fin.cases 0 (Fin.succ ∘ Fin.cases y σ)) ∘
      (Fin.cases 0 (fun i : Fin r => i.succ.succ)) =
      Fin.cases (Fin.succ (0 : Fin (n+1))) ((Fin.succ ∘ Fin.succ) ∘ σ) :=
  funext (Fin.cases rfl fun _ => rfl)

set_option maxHeartbeats 650000 in
theorem predecessor (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512)
    (vq : Pf Γ (valid w q) T) (vp : Pf Γ (valid w p) 512)
    (pq : Pf Γ (edge w p q) 512) (eq : Pf Γ (eqAt w p y x) 512) :
    Pf Γ (tr w p (Fin.cases y σ) (beforeF φ)) (D-80) := by
  have h : depth (beforeF φ) ≤ B+4 := by
    unfold F at hh
    simp only [beforeF,depth,depth_rename,B]
    omega
  have i := Force.intoBinder Γ w
  let τ : Fin (r+2) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ Fin.cases y σ)
  have j := Force.intoBelow (Force.binder Γ w) (w.map Fin.succ) p.succ τ (.mem 0 1)
  have k := comp i j
  have m : Pf _ (memAt ((w.map Fin.succ).map Fin.succ) 0 (Fin.succ 0) y.succ.succ) T :=
    Force.topForced (Force.binder Γ w) (w.map Fin.succ) p.succ τ (.mem 0 1)
  have name' := carryName j (Force.topName Γ w)
  have yes := forceBeforeAt (p:=p.succ.succ) (b:=Fin.succ 0) (s:=0) (y:=y.succ.succ)
    (a.map k) hh (carryChildren k c)
    name' (carryValid k vq) (carryValid k vp)
    (Force.topValid (Force.binder Γ w) (w.map Fin.succ) p.succ τ (.mem 0 1))
    (carryEdge k pq) (Force.topEdge (Force.binder Γ w) (w.map Fin.succ) p.succ τ (.mem 0 1))
    (carryEq k eq) m
  apply pad (Force.allI (d:=D-90) h ?_) (by decide)
  apply Force.impI (d:=D-100) (by rw [beforeF,depth] at h; omega)
  rw [Force.trRename,skipName]
  exact yes

theorem progressAt (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512)
    (vq : Pf Γ (valid w q) T) (prog : Pf Γ (tr w q σ (progressiveF φ)) T)
    (vp : Pf Γ (valid w p) 512) (pq : Pf Γ (edge w p q) 512)
    (ny : Pf Γ (named w y) T) (eq : Pf Γ (eqAt w p y x) 512) :
    Pf Γ (tr w p (Fin.cases y σ) φ) (D-70) := by
  have h : depth (progressiveF φ) ≤ B+4 := by
    unfold F at hh
    simp only [progressiveF,beforeF,depth,depth_rename,B]
    omega
  have pr := Force.allE h prog ny
  have pred := predecessor a hh c vq vp pq eq
  exact pad (Force.mp (a:=beforeF φ) (b:=φ) (e:=D-80)
    (by rw [progressiveF,depth] at h; omega) pr
    (pad vp (by decide)) (pad pq (by decide)) pred) (by decide)

set_option maxHeartbeats 650000 in
theorem proveClaim (a : Data Γ w) (hh : depth φ ≤ F)
    (c : Pf Γ (childClaims w q x σ φ) 512)
    (vq : Pf Γ (valid w q) T) (prog : Pf Γ (tr w q σ (progressiveF φ)) T) :
    Pf Γ (claim w q x σ φ) (D-54) := by
  let w' := w.map Fin.succ
  let w'' := w'.map Fin.succ
  let Δ := Atoms.EqLogic.lower Γ w q
  have i : Force.extend Fin.succ Γ Δ := Atoms.EqLogic.liftLower Γ w q
  have v : Pf Δ (valid w' 0) 512 := get (.tail _ List.mem_cons_self)
  have l : Pf Δ (edge w' 0 q.succ) 512 := get List.mem_cons_self
  let Λ := eqAt w'' (Fin.succ 0) 0 x.succ.succ :: Force.binder Δ w'
  have j : Force.extend Fin.succ Δ Λ := fun _ u => .tail _ (Force.intoBinder Δ w' _ u)
  have k := comp i j
  have ny : Pf Λ (named w'' 0) T := get (.tail _ List.mem_cons_self)
  have eq : Pf Λ (eqAt w'' (Fin.succ 0) 0 x.succ.succ) 512 := get List.mem_cons_self
  have v' := carryValid j v
  have l' := carryEdge j l
  have yes := progressAt (p:=Fin.succ 0) (y:=0) (a.map k) hh (carryChildren k c)
    (carryValid k vq) (carryTr k prog) v' l' ny eq
  have room := claimDepth w q x σ hh
  apply yes.impI.impI.allI.impI.impI.allI.enlarge _ (by decide)
  simp only [Site.map,w'',w',claim,atCondition,
    compareAt,price,depth,K,Function.comp_def] at room ⊢
  omega

theorem proveStep (a : Data Γ w) (hh : depth φ ≤ F)
    (vq : Pf Γ (valid w q) T) (prog : Pf Γ (tr w q σ (progressiveF φ)) T) :
    Pf Γ (stepFormula w q σ φ) D := by
  let h := childClaims (w.map Fin.succ) q.succ 0 (Fin.succ ∘ σ) φ
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=h)
  have yes := proveClaim (x:=0) (a.map i) hh (get List.mem_cons_self)
    (carryValid i vq) (carryTr i prog)
  have room := stepDepth w q σ hh
  apply yes.impI.allI.enlarge _ (by decide)
  simp only [stepFormula,h,price,depth,K] at room ⊢
  omega

open private Force.writeTest from Q5Bounds.Q5.Lower.Frontend.CodeSetProgress
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround

theorem fromTotal (a : Data Γ w) (hh : depth φ ≤ F)
    (vq : Pf Γ (valid w q) T) (t : Pf Γ (total w q σ φ) (D+3)) :
    Pf Γ (tr w q σ (.all φ)) (D+20) := by
  have i := Force.intoBinder Γ w
  have t' := carry i t
  rw [renTotal] at t'
  have y := specializeTotal hh t' 0
  have valid' := carryValid i vq
  have edge' := Force.self (a.map i).order valid'
  have eq := ap ((a.map i).here.refl q.succ 0) valid'
  have yes := specializeClaim (e:=T+1) hh y (pad valid' (by decide)) edge'
    (pad (Force.topName Γ w) (by decide)) eq
  have h : depth (.all φ) ≤ B+4 := by
    unfold F at hh
    rw [depth,B]
    omega
  exact pad (Force.allI h yes) (by decide)

theorem forceInduction (a : Data Γ w) (hh : depth φ ≤ F)
    (ground : Pf Γ (rule w σ φ) D) (p : Fin n) :
    Pf Γ (tr w p σ (inductionF φ)) (D+30) := by
  have i := Force.intoBelow Γ w p σ (progressiveF φ)
  have vq := Force.topValid Γ w p σ (progressiveF φ)
  have prog := Force.topForced Γ w p σ (progressiveF φ)
  have br := proveStep (a.map i) hh vq prog
  have gr := carry i ground
  rw [renRule] at gr
  have all := ap (specializeRule hh gr 0) br
  have yes := fromTotal (a.map i) hh vq all
  have h : depth (inductionF φ) ≤ B+4 := by
    rw [Line.Ground.depth_induction,B]
    unfold F at hh
    omega
  exact Force.impI (a:=progressiveF φ) (b:=.all φ) h yes

def nameInduction : Prepare.Form :=
  rule Force.progressSite Force.progressSlots (invariantF Line.acceptable)

private theorem invariantDepthOf (b : HF.Formula 1) (h : depth b ≤ 2^245) :
    depth (invariantF b) ≤ F := by
  have d := Line.Ground.depth_line h
  rw [invariantF,depth,depth,F]
  omega

theorem invariantDepth : depth (invariantF Line.acceptable) ≤ F :=
  invariantDepthOf _ Line.acceptable_depth245

theorem nameInductionDepth : depth nameInduction ≤ 2^249+7 :=
  ruleDepth Force.progressSite Force.progressSlots invariantDepth

private theorem guardNames {Γ : List Prepare.Form} {u : Prepare.Form}
    (h : Pf Γ u (D+30)) (b : depth u ≤ 2^249) :
    Pf Γ (Prepare.onNames u) (D+42) := by
  have x : Pf (Prepare.live 8 :: Prepare.live 7 :: Prepare.live 6 ::
      Prepare.live 5 :: Prepare.live 4 :: Prepare.valid :: Γ) u (D+30) :=
    h.weaken fun _ i => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ i)))))
  apply x.impI.impI.impI.impI.impI.impI.enlarge _ le_rfl
  simp only [price,Prepare.live,Prepare.valid,depth,K]
  omega

variable {Ω : List (HF.Formula 1)}

theorem foundation (a : Data (Prepare.site :: raised Ω) Force.progressSite)
    (ground : Pf (Prepare.site :: raised Ω) nameInduction D) :
    Prepare.Proof (Prepare.site :: raised Ω) (Prepare.onNames Prepare.induction) Prepare.H := by
  have b : depth (tr Force.progressSite 0 Force.progressSlots
      (inductionF (invariantF Line.acceptable))) ≤ 2^249 := by
    have d := invariantDepth
    unfold F at d
    apply (Line.Ground.depth_bound ..).trans
    rw [Line.Ground.depth_induction]
    omega
  rw [Prepare.induction,Force.writeTest]
  exact pad (guardNames (forceInduction a invariantDepth ground 0) b) (by decide)

/-- All equality inputs use the same four fresh slots as the existing
site laws. The induction instance stays in the original twelve slots. -/
theorem prepareLaws (laws : Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (e : Atoms.EqLaw Ω)
    (h : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp (eqAt Atoms.site 0 2 2)) T)
    (t : Pf (Atoms.context Ω) ((valid Atoms.site 0).imp ((eqAt Atoms.site 0 1 2).imp
      ((eqAt Atoms.site 0 2 3).imp (eqAt Atoms.site 0 1 3)))) T)
    (ground : Pf (Prepare.site :: raised Ω) nameInduction D) :
    Prepare.Laws Ω :=
  ⟨laws,foundation (Data.ofFixed laws e h t) ground⟩

end Q5Bounds.Frontend.SetProof.Foundation
end
