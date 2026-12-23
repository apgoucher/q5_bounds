import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBase

/-! # Pick the least ordinal with the prescribed property

Assume no least witness exists. Induct on membership to exclude every
witness below θ. At a trial ordinal, each smaller ordinal is still
below θ, so any witness here would immediately be a least witness.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf get carry pad ap)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose Decide
open GraphKit.Orders (regularF inLevelF dep_in)
variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {θ x i j s V g w u y α β : Fin n} {R : HF.Formula (k+2)}
  {σ : Fin k → Fin n} {f : Fin n → Fin m} {Q : HF.Formula n}

open Q5Bounds.Theory (ordinalFormula)
open Line.Ground (inductionF progressiveF beforeF)
open GroundRules (Ready Rule)

private def avoid (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x i : Fin n) :=
  HF.Formula.imp (.mem i θ) ((atPair R σ x i).imp .bot)

private def prior (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x i : Fin n) :=
  HF.Formula.all (.imp (.mem 0 i.succ) (avoid R (Fin.succ ∘ σ) θ.succ x.succ 0))

private def statement (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x : Fin n) :=
  ex (least R (Fin.succ ∘ σ) θ.succ x.succ 0)

private theorem renAvoid :
    rename f (avoid R σ θ x i) = avoid R (f ∘ σ) (f θ) (f x) (f i) := by
  simp only [avoid,rename,renPair]

private def minTest (R : HF.Formula (k+2)) : HF.Formula (k+3) :=
  avoid R (fun i => i.succ.succ.succ) 2 1 0

private theorem minDepth (s : depth R ≤ 300) : depth (minTest R) ≤ 2^251 := by
  simp only [minTest,avoid,atPair,depth,depth_rename]
  omega

def minRules (R : HF.Formula (k+2)) (count : k ≤ 8) (size : depth R ≤ 300) : List Rule :=
  [Rule.induct (minTest R) ((Nat.add_le_add_right count 2).trans (by decide)) (minDepth size)]

private theorem leastChosen (s : depth R ≤ 300)
    (o : Pf Γ (ordinalFormula θ) 48)
    (h : Pf Γ (.mem i θ) 0) (v : Pf Γ (atPair R σ x i) 0)
    (ih : Pf Γ (prior R σ θ x i) 0) :
    Pf Γ (statement R σ θ x) 145 := by
  let a := HF.Formula.mem 0 i.succ
  have j := added a Γ
  have inside : Pf _ (.mem 0 θ.succ) 78 :=
    Order.Compose.trans (s:=θ.succ) (t:=i.succ) (x:=0)
      (carry j o) (carry j h) (get (d:=0) List.mem_cons_self)
  have pre : Hit Γ (prior R σ θ x i) 0 := ⟨ih,by
    simp only [prior,avoid,atPair,depth,depth_rename]; omega⟩
  have h₁ := (pre.fresh.under a).ap (get (d:=0) List.mem_cons_self)
  have h₂ := h₁.ap inside
  have r : Goal Γ (least R σ θ x i) 133 :=
    (done h).leftRight ((done v).leftRight (done h₂.pf).imp.all)
  apply Deriv.exI (p:=least R (Fin.succ ∘ σ) θ.succ x.succ 0) (d:=133) i
  · rw [renLeast]
    exact r (small (leastSize s ..))
  · exact fits (by rw [depth_ex]; have := leastSize s (Fin.succ ∘ σ) θ.succ x.succ 0; omega)

private def progress (R : HF.Formula (k+2)) (σ : Fin k → Fin n) (θ x : Fin n) :=
  HF.Formula.all ((prior R (Fin.succ ∘ σ) θ.succ x.succ 0).imp
    (avoid R (Fin.succ ∘ σ) θ.succ x.succ 0))

private theorem advance (s : depth R ≤ 300) (o : Pf Γ (ordinalFormula θ) 48)
    (no : Pf Γ ((statement R σ θ x).imp .bot) 0) :
    Pf Γ (progress R σ θ x) 156 := by
  let Δ := atPair R (Fin.succ ∘ σ) x.succ 0 :: HF.Formula.mem 0 θ.succ ::
    prior R (Fin.succ ∘ σ) θ.succ x.succ 0 :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ :=
    fun _ h => .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))
  have yes := leastChosen (Γ:=Δ) (σ:=Fin.succ ∘ σ) (x:=x.succ) (θ:=θ.succ) (i:=0)
    s (carry j o) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
      (get (.tail _ (.tail _ List.mem_cons_self)))
  have a := carry j no
  rw [rename,statement,Line.rename_ex,renLeast] at a
  have bad : Pf Δ .bot 146 := ap a yes
  have proof : Goal Γ (progress R σ θ x) 156 := (done bad).imp.imp.imp.all
  exact proof (by simp only [progress,prior,avoid,atPair,depth,depth_rename]; omega)

theorem minimum {count : k ≤ 8} {size : depth R ≤ 300} (law : Ready Γ (minRules R count size))
    (reg : Pf Γ (regularF θ) 24) (h : Pf Γ (.mem i θ) 24) (p : Pf Γ (atPair R σ x i) 24) :
    Pf Γ (ex (least R (Fin.succ ∘ σ) θ.succ x.succ 0)) (2^210) := by
  let P := (statement R σ θ x).imp .bot
  have ind := law.induct (P:=minTest R) (a:=by omega) (s:=minDepth size)
    List.mem_cons_self (Fin.cases x (Fin.cases θ σ))
  simp only [inductionF,progressiveF,beforeF,minTest,rename,renAvoid] at ind
  have step : Pf Γ ((progress R σ θ x).imp
      (.all (avoid R (Fin.succ ∘ σ) θ.succ x.succ 0))) (2*(k+2)) := ind
  have q := advance (Γ:=P :: Γ) (σ:=σ) (x:=x) size (extra P (ordOfReg reg))
    (get List.mem_cons_self)
  have z := ap (extra P step) q
  have allNo := (Hit.mk z (by simp only [avoid,atPair,depth,depth_rename]; omega)).atSlot i
  rw [renAvoid] at allNo
  have bad := ap (ap allNo.pf (extra P h)) (extra P p)
  have d : depth (statement R σ θ x) ≤ 328 := by
    rw [statement,depth_ex]; have := leastSize size (Fin.succ ∘ σ) θ.succ x.succ 0; omega
  change Pf Γ (statement R σ θ x) (2^210)
  apply bad.impI.classical.enlarge _ (by omega)
  simp only [P,price,depth,Force.K]
  omega

end Q5Bounds.Frontend.SetProof.CollectBounds
end
