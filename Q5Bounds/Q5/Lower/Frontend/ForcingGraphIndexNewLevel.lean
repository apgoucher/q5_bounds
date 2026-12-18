import Q5Bounds.Q5.Lower.Frontend.CodeComposeRankUnique

/-! # Uniqueness of levels by induction on arbitrary input sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order.Compose.Lambda
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth)
open Force (Pf get ap pad carry)
open Line.Ground (inductionF progressiveF beforeF)
variable {n m : Nat} {Γ : List (HF.Formula n)} {s u v w t x y : Fin n}

def holds (s : Fin n) := HF.Formula.all (.all ((level s.succ.succ 1).imp
  ((level s.succ.succ 0).imp (.eq 1 0))))
def prior (s : Fin n) := HF.Formula.all ((HF.Formula.mem 0 s.succ).imp (holds 0))
def Q : HF.Formula 1 := holds 0

theorem renHolds (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (holds s) = holds (σ s) := by
  simp only [holds,rename,renLevel]; rfl

theorem renPrior (σ : Fin n → Fin m) (s : Fin n) :
    rename σ (prior s) = prior (σ s) := by
  rw [prior,rename,rename,rename,renHolds]; rfl

theorem holdDepth (s : Fin n) : depth (holds s) ≤ 70 := by
  have a := levelDepth s.succ.succ 1
  have b := levelDepth s.succ.succ 0
  simp only [holds,depth]; omega

def Inclusion : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {s u v x : Fin n}, EqEnv Γ →
    Pf Γ (prior s) 0 → Pf Γ (level s u) 0 → Pf Γ (level s v) 0 →
    Pf Γ (.mem x u) 0 → Pf Γ (.mem x v) 1024

private theorem direction (inc : Inclusion) (eq : EqEnv Γ)
    (ih : Pf Γ (prior s) 0) (l : Pf Γ (level s u) 0) (r : Pf Γ (level s v) 0) :
    Goal (Γ.map (rename Fin.succ))
      ((HF.Formula.mem 0 u.succ).imp (.mem 0 v.succ)) 1026 := by
  let P := HF.Formula.mem 0 u.succ
  have i := added P Γ
  have h := carry i ih
  have a := carry i l
  have b := carry i r
  rw [renPrior] at h
  rw [renLevel] at a b
  exact (done (inc (x:=0) (eq.next P) h a b (get List.mem_cons_self))).imp

private theorem agree (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ih : Pf Γ (prior s) 0) (l : Pf Γ (level s u) 0) (r : Pf Γ (level s v) 0) :
    Pf Γ (.eq u v) 1055 := by
  have both := ((direction inc eq ih l r).leftRight (direction inc eq ih r l)).all
  exact ap (Decide.CheckUnique.extAt (get (d:=0) ext) u v) (both (of_decide_eq_true rfl))

private theorem holdsAt (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (ih : Pf Γ (prior s) 0) : Pf Γ (holds s) 1067 := by
  let L := level s.succ.succ 1
  let R := level s.succ.succ 0
  let Δ := (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have fresh := Force.comp (up Γ) (up (Γ.map (rename Fin.succ)))
  have h := carry fresh ih
  rw [renPrior] at h
  have env : EqEnv (R::L::Δ) := (eq.fresh.fresh.push L).push R
  have ext' : closed (n+2) (PureZFCore.sentence .extensionality) ∈ R::L::Δ :=
    .tail _ (.tail _ (fresh _ ext))
  have res := agree (s:=s.succ.succ) (u:=1) (v:=0) inc env ext'
    (extra R (extra L h)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have proof : Goal Γ (holds s) 1067 := (done res).imp.imp.all.all
  exact proof (small (holdDepth s))

private theorem progress (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ) :
    Pf Γ (.all (.imp (prior 0) (holds 0))) 1073 := by
  let P := prior (0 : Fin (n+1))
  have p := holdsAt (s:=0) inc (eq.next P) ((added P Γ) _ ext) (get List.mem_cons_self)
  have q : Goal Γ (.all (.imp (prior 0) (holds 0))) 1073 := (done p).imp.all
  have h := holdDepth (0 : Fin (n+1))
  have k := holdDepth (0 : Fin (n+2))
  exact q (by simp only [prior,depth]; omega)

theorem unique (inc : Inclusion) (eq : EqEnv Γ)
    (ext : closed n (PureZFCore.sentence .extensionality) ∈ Γ)
    (i : closed n (inductionF Q) ∈ Γ) :
    Pf Γ (rename Fin.elim0 (GraphCollect.Assemble.Gap.univalent GraphKit.levelFormula)) 1500 := by
  have a : Pf Γ (closed n (inductionF Q)) 0 := get i
  simp only [closed,inductionF,progressiveF,beforeF,Q,rename,renHolds] at a
  have all : Pf Γ (.all (holds 0)) 1074 := ap a (progress inc eq ext)
  change Pf Γ (rename Fin.elim0 (.all (holds 0))) 1500
  rw [rename,renHolds]
  exact pad all (by decide)

private theorem one (ih : Pf Γ (prior s) 0) (t₀ : Pf Γ (.mem t s) 24)
    (a : Pf Γ (level t w) 60) (b : Pf Γ (level t y) 60) :
    Pf Γ (.eq w y) 62 := by
  have sz : depth (prior s) ≤ 430 := by
    have := holdDepth (0 : Fin (n+1))
    simp only [prior,depth]; omega
  have c := (Hit.mk ih sz).atSlot t
  rw [rename,rename,renHolds] at c
  have d := (c.ap t₀).atSlot w
  rw [rename,rename,renLevel,rename,renLevel,rename] at d
  have h := d.atSlot y
  rw [rename,renLevel,rename,renLevel,rename] at h
  exact ((h.ap a).ap b).pf

private theorem enter (eq : EqEnv Γ) (same : Pf Γ (.eq w y) 62)
    (a : Pf Γ (sub x w) 24) (b : Hit Γ (powers v y) 24) :
    Pf Γ (.mem x v) 230 := by
  have ch := eq.substitute (sub 0 1) (of_decide_eq_true rfl) (two x w) (two x y)
    (d:=62) (Fin.cases (pad (eq.refl x) (by decide)) (Fin.cases same fun i => i.elim0))
  have r : Hit Γ ((sub x y).imp (.mem x v)) 26 := b.atSlot x
  exact pad (r.ap (ap ch a)).pf (by decide)

private theorem send (eq : EqEnv Γ) (ih : Pf Γ (prior s) 0)
    (t₀ : Pf Γ (.mem t s) 24) (a : Pf Γ (level t w) 60)
    (sx : Pf Γ (sub x w) 24) (b : Pf Γ (level s v) 0) :
    Pf Γ (.mem x v) 400 := by
  have A := (Hit.mk b (small (levelDepth ..))).graph
  let P := record 0 s.succ v.succ
  have B := A.opened
  have C := (B.left.rowAt B.right.pf).cover (t:=t.succ) (Force.carry (added P Γ) t₀)
  let D := andF (entry (Fin.succ (0 : Fin (n+1))) t.succ.succ 0) (powers v.succ.succ 0)
  have G := B.left.push D
  rw [renGood] at G
  have e := Force.comp (added P Γ) (added D _)
  have h := Force.carry e ih
  have k := Force.carry e a
  rw [renPrior] at h
  rw [renLevel] at k
  have same := one h (Force.carry e t₀) k (levelOf G C.opened.left.pf)
  have got := enter (x:=x.succ.succ) ((eq.next P).next D) same (Force.carry e sx) C.opened.right
  exact pad (A.elim (C.elim (done got)) (of_decide_eq_true rfl)) (by decide)

/-- Read the first record backwards at x, and the other record forwards
at the very same child t. Uniqueness is used only on t ∈ s. -/
theorem inclusion : Inclusion := by
  intro n Γ s u v x eq ih a b xu
  have A := (Hit.mk a (small (levelDepth ..))).graph
  let P := record 0 s.succ u.succ
  have B := A.opened
  have C := (B.left.rowAt B.right.pf).justify (x:=x.succ) (Force.carry (added P Γ) xu)
  let D := andF (.mem 0 s.succ.succ) (subsetAt (Fin.succ (0 : Fin (n+1))) 0 x.succ.succ)
  have G := B.left.push D
  rw [renGood] at G
  let E := andF (entry (Fin.succ (Fin.succ (0 : Fin (n+1)))) 1 0)
    (sub x.succ.succ.succ 0)
  have J := G.push E
  rw [renGood] at J
  have j := Force.comp (Force.comp (added P Γ) (added D _)) (added E _)
  have h := Force.carry j ih
  have k := Force.carry j b
  rw [renPrior] at h
  rw [renLevel] at k
  have L := C.opened.right.opened
  have got := send (x:=x.succ.succ.succ) (((eq.next P).next D).next E)
    h (C.opened.left.push E).pf (levelOf J L.left.pf) L.right.pf k
  exact pad (A.elim (C.elim (C.opened.right.elim (done got))) (of_decide_eq_true rfl))
    (by decide)

end Q5Bounds.Frontend.SetProof.Order.Compose.Lambda
end
