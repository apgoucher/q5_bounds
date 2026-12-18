import Q5Bounds.Q5.Lower.Frontend.CodeStrongBase

/-! # Strong numerical induction using one paid prefix test

An arbitrary progressive proof may use the old prefix and the guard
for its actual index. Its parameters need no numerical guards. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Strong
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {y i j X b : Fin n} {P : HF.Formula 5} {σ : Fin 4 → Fin n}

/-- Bind the index of the test below a new cut. The body skips the
cut variable, preserving the four parameter slots. -/
def before (P : HF.Formula 5) :=
  DecoderLookup.before (rename (Fin.cases 0 (fun j : Fin 4 => j.succ.succ)) P)

theorem beforeDepth (P : HF.Formula 5) : depth (before P) = depth P + 2 := by
  simp only [before,DecoderLookup.before,depth,depth_rename,Nat.zero_max]

theorem beforeAt (P : HF.Formula 5) (σ : Fin 4 → Fin n) (i : Fin n) :
    test (before P) σ i =
      .all (.imp (.mem 0 i.succ) (test P (Fin.succ ∘ σ) 0)) := by
  unfold test before DecoderLookup.before
  rw [rename,rename,rename,Line.rename_comp]
  congr 3
  exact funext (Fin.cases rfl fun _ => rfl)

private theorem vacuous (h : depth P ≤ 1000) (a : Pf Γ (empty i) 24) :
    Pf Γ (test (before P) σ i) (d+15000) := by
  rw [beforeAt]
  let u := test P (Fin.succ ∘ σ) 0
  let Δ := HF.Formula.mem 0 i.succ :: Γ.map (rename Fin.succ)
  have v : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 i.succ) .bot) 26 :=
    a.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have bad : Pf Δ .bot 27 := ap (extra _ v) (get (d:=0) List.mem_cons_self)
  apply (extra (u.imp .bot) bad).impI.classical.impI.allI.enlarge
  · simp only [u,price,depth,test,depth_rename,K]
    omega
  · omega

/-- Only the leading index slot changes. -/
private theorem changeIndex (env : Order.EqEnv Γ) (h : depth P ≤ 1000)
    (e : Pf Γ (.eq b i) 0) (a : Pf Γ (test P σ i) d) :
    Pf Γ (test P σ b) (d+12100) := by
  have s : Order.AtRank.Agree K Γ (Fin.cases i σ) (Fin.cases b σ) 10 := by
    intro j
    cases j using Fin.cases with
    | zero =>
      exact ⟨pad (Order.AtRank.symm (by decide) env e) (by decide),pad e (by decide)⟩
    | succ j =>
      have r := pad (e:=10) (Order.AtRank.refl (k:=K) (by decide) env (σ j)) (by decide)
      exact ⟨r,r⟩
  have k := Order.AtRank.congr env P (by unfold K; omega) _ _ s (by decide)
  exact pad (ap k a) (by omega)

/-- Given the old prefix and the new point, extend to the successor. -/
private theorem advance (env : Order.EqEnv Γ) (h : depth P ≤ 1000)
    (s : Pf Γ (successor i j) 24) (old : Pf Γ (test (before P) σ i) 51)
    (u : Pf Γ (test P σ i) d) :
    Pf Γ (test (before P) σ j) (d+15000) := by
  rw [beforeAt] at old ⊢
  let t := test P (Fin.succ ∘ σ) 0
  let m := HF.Formula.mem 0 j.succ
  let Δ := m :: Γ.map (rename Fin.succ)
  let Θ := t.imp .bot :: Δ
  have old' : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 i.succ) t) 53 :=
    old.fresh.enlarge (max_le le_rfl (fit (by simp only [depth,test,depth_rename]; omega))) le_rfl
  have l : Pf Θ (t.imp .bot) 0 := get List.mem_cons_self
  have neg : Pf Θ (.imp (.mem 0 i.succ) .bot) 57 :=
    (ap (extra _ l) (ap (extra _ (extra _ (extra _ old')))
      (get (d:=0) List.mem_cons_self))).impI.enlarge (of_decide_eq_true rfl) le_rfl
  have sides : Pf (Γ.map (rename Fin.succ)) (Superhuge.both m
      (orF (.mem 0 i.succ) (.eq 0 i.succ))) 26 :=
    s.fresh.enlarge (of_decide_eq_true rfl) le_rfl
  have disj := ap (extra m (sides.left (of_decide_eq_true rfl))) (get (d:=0) List.mem_cons_self)
  have eq : Pf Θ (.eq 0 i.succ) 58 := ap (extra _ disj) neg
  let v := HF.Formula.eq 0 i.succ
  have mat := raise m u
  rw [renameTest] at mat
  have result : Pf (v :: Θ) t (d+12100) :=
    changeIndex (((env.next m).push _).push v) h (get List.mem_cons_self)
      (extra _ (extra _ mat))
  have bad := eq.cut (ap (extra v l) result)
  apply bad.impI.classical.impI.allI.enlarge
  · simp only [price,depth,m,t,test,depth_rename,K]
    omega
  · omega

/-- Progress is uniform in all renamed and extended contexts. -/
def Progressive (Γ : List (HF.Formula n)) (P : HF.Formula 5) (σ : Fin 4 → Fin n)
    (d : Nat) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ {i : Fin m}, Pf Δ (number i) 512 → Pf Δ (test (before P) (f ∘ σ) i) 51 →
      Pf Δ (test P (f ∘ σ) i) d

theorem Progressive.cases (a : Progressive Γ P σ d) (env : Order.EqEnv Γ)
    (h : depth (before P) ≤ 1000) : Cases Γ (before P) σ (d+15000) := by
  have sm : depth P ≤ 1000 := by rw [beforeDepth] at h; omega
  refine ⟨h, ?_, ?_⟩
  · intro m Δ f ext i z _
    exact vacuous sm z
  · intro m Δ f ext i j s ni _ ih
    exact advance (env.map ext) sm s ih (a ext ni ih)

theorem Progressive.induct (a : Progressive Γ P σ d) (env : Order.EqEnv Γ)
    (w : Domain Γ X) (h : depth (before P) ≤ 1000)
    (s : Order.closed n (RawSeparate.sepF (before P)) ∈ Γ) (t : Pf Γ (number y) 512) :
    Pf Γ (test P σ y) (d+16384) := by
  have pre := (a.cases env h).induct w s t
  have fin := a (Force.addContext Γ (test (before P) σ y)) (extra _ t)
    (get List.mem_cons_self)
  apply (pre.cut fin).enlarge
  · rw [beforeDepth] at h
    simp only [price,depth,test,depth_rename,beforeDepth,K]
    omega
  · omega

end Q5Bounds.Frontend.SetProof.Strong
end
