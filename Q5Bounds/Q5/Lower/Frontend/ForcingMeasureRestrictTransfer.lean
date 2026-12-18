import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportPair
import Q5Bounds.Q5.Lower.Frontend.CodeRegion
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply

/-! # Restricting a huge pair to a region -/

noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Restrict
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.Relativize (rel)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Seed.Support (Env)
open Order.AtRank (extra)
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {r n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c : Fin n} {P Q : HF.Formula n}
  {σ : Fin r → Fin n} {i j l : Fin r} {p q : HF.Formula r} {v : HF.Formula (r+1)}

/-! Ordinary deductions for restricting a huge pair to a region.
A guard may use the old values of all but the first k slots, so it can
account for a witness before nested quantifiers have all been opened. -/

structure Assumptions (Γ : List (HF.Formula n)) (U : Fin n) : Prop where
  eq : Env Γ
  region : Pr Γ (rename (fun _ => U) Line.regionF) 0

theorem Assumptions.map (s : Assumptions Γ U) (i : Force.extend f Γ Δ) :
    Assumptions Δ (f U) := by
  have l := move i s.region
  rw [Line.rename_comp] at l
  exact ⟨s.eq.map i,l⟩

theorem Assumptions.push (s : Assumptions Γ U) (P : HF.Formula n) :
    Assumptions (P :: Γ) U := ⟨s.eq.push P,extra P s.region⟩

theorem Assumptions.fresh (s : Assumptions Γ U) :
    Assumptions (Γ.map (rename Fin.succ)) U.succ :=
  s.map (fun _ h => List.mem_map_of_mem h)

theorem Assumptions.below (s : Assumptions Γ U) (l : Pr Γ (.mem x U) d)
    (h : Pr Γ (.mem y x) e) : Pr Γ (.mem y U) (max (max 28 d+1) e+1) := by
  have reg := s.region
  have size : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and] at reg size
  have t : Pr Γ (.imp (.mem x U) (.imp (.mem y x) (.mem y U))) 28 :=
    (((reg.left (cost (size.trans (by decide)))).allE x).allE y).enlarge
      (of_decide_eq_true rfl) le_rfl
  exact ap (ap t l) h

def Live (Γ : List (HF.Formula n)) (U : Fin n) (σ : Fin r → Fin n) (k : Nat) :=
  ∀ i, k ≤ i.val → Pr Γ (.mem (σ i) U) 0

def push (σ : Fin r → Fin n) : Fin (r+1) → Fin (n+1) := Fin.cases 0 (Fin.succ ∘ σ)

theorem Live.add (b : Live Γ U σ k) (P : HF.Formula n) : Live (P :: Γ) U σ k :=
  fun i h => extra P (b i h)

theorem Live.lift (b : Live Γ U σ k) :
    Live (Γ.map (rename Fin.succ)) U.succ (push σ) (k+1) := by
  intro i
  cases i using Fin.cases with
  | zero => intro h; change k+1 ≤ 0 at h; omega
  | succ j =>
    intro h
    exact (b j (Nat.le_of_succ_le_succ h)).subst Fin.succ

theorem Live.next (b : Live Γ U σ 0) :
    Live (.mem 0 U.succ :: Γ.map (rename Fin.succ)) U.succ (push σ) 0 := by
  intro i _
  cases i using Fin.cases with
  | zero => exact take List.mem_cons_self
  | succ j => exact extra _ (b.lift j.succ (Nat.succ_pos _))

def guardCost (p : HF.Formula r) : Nat := (depth p+1)*100000
def height (p : HF.Formula r) : Nat := (depth p+1)*1000000

def Guard (p : HF.Formula r) (i : Fin r) (k : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {U : Fin n} {σ : Fin r → Fin n},
    Assumptions Γ U → Live Γ U σ k → depth p ≤ 500 → Pr Γ (rename σ p) 0 →
      Pr Γ (.mem (σ i) U) (guardCost p)

def Down (p : HF.Formula r) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {U : Fin n} {σ : Fin r → Fin n},
    Assumptions Γ U → Live Γ U σ 0 → depth p ≤ 420 → Pr Γ (rename σ p) 0 →
      Pr Γ (rel p U σ) (height p)

def Up (p : HF.Formula r) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {U : Fin n} {σ : Fin r → Fin n},
    Assumptions Γ U → Live Γ U σ 0 → depth p ≤ 420 → Pr Γ (rel p U σ) 0 →
      Pr Γ (rename σ p) (height p)

theorem useAt (h : Pr Γ P d) (g : Pr (P::Γ) Q e)
    (l : depth P ≤ 1000) (r : depth Q ≤ 1000) :
    Pr Γ Q (max d e + 3) :=
  (h.cut g).enlarge (max_le (max_le le_rfl (cost (by rw [depth]; omega))) le_rfl) (by omega)

theorem Down.imp (a : Up p) (b : Down q) : Down (p.imp q) := by
  intro n Γ U σ s v bd h
  rw [rename] at h
  rw [rel]
  have l := relDepth p U σ
  have r := relDepth q U σ
  have size := depth_rename σ q
  rw [depth] at bd
  let A := rel p U σ
  have t := a (s.push A) (v.add A) (by omega) (take List.mem_cons_self)
  have u := ap (extra A h) t
  have w := b ((s.push A).push (rename σ q)) ((v.add A).add _) (by omega) (take List.mem_cons_self)
  exact (useAt u w (by omega) (by omega)).impI.enlarge
    (max_le le_rfl (cost (by simp only [A,depth]; omega))) (by simp only [height,depth]; omega)

theorem Up.imp (a : Down p) (b : Up q) : Up (p.imp q) := by
  intro n Γ U σ s v bd h
  rw [rel] at h
  rw [rename]
  have r := relDepth q U σ
  have size := depth_rename σ q
  have size' := depth_rename σ p
  rw [depth] at bd
  let A := rename σ p
  have t := a (s.push A) (v.add A) (by omega) (take List.mem_cons_self)
  have u := ap (extra A h) t
  have w := b ((s.push A).push (rel q U σ)) ((v.add A).add _) (by omega) (take List.mem_cons_self)
  exact (useAt u w (by omega) (by omega)).impI.enlarge
    (max_le le_rfl (cost (by simp only [A,depth]; omega))) (by simp only [height,depth]; omega)

theorem Down.all (a : Down v) : Down (.all v) := by
  intro n Γ U σ s b bd h
  rw [rename] at h
  rw [rel]
  rw [depth] at bd
  have r := relDepth v U.succ (push σ)
  have l := depth_rename (push σ) v
  let G : HF.Formula (n+1) := .mem 0 U.succ
  let X := rename (push σ) v
  have hx : Pr (Γ.map (rename Fin.succ)) X 2 :=
    h.fresh.enlarge (max_le le_rfl (cost (by rw [depth]; change depth (rename (push σ) v) + 1 ≤ _; omega))) le_rfl
  have w := a ((s.fresh.push G).push X) (b.next.add X) (by omega) (take List.mem_cons_self)
  exact (w.inlineProof (extra G hx)).impI.allI.enlarge
    (max_le (max_le le_rfl (cost (by simp only [G,depth]; omega)))
      (cost (by simp only [G,depth]; omega))) (by simp only [height,depth]; omega)

theorem Up.all (g : Guard (.imp v .bot) 0 1) (a : Up v) : Up (.all v) := by
  intro n Γ U σ s b bd h
  rw [rel] at h
  rw [rename]
  rw [depth] at bd
  have r := relDepth v U.succ (push σ)
  have l := depth_rename (push σ) v
  let G : HF.Formula (n+1) := .mem 0 U.succ
  let X := rename (push σ) v
  let Y := rel v U.succ (push σ)
  have hx : Pr (Γ.map (rename Fin.succ)) (G.imp Y) 2 :=
    h.fresh.enlarge (max_le le_rfl (cost (by change depth (.all (G.imp Y)) ≤ _; simp only [G,Y,depth]; omega))) le_rfl
  have w := a ((s.fresh.push G).push Y) (b.next.add Y) (by omega) (take List.mem_cons_self)
  have u := (w.inlineProof (ap (extra G hx) (take (d:=0) List.mem_cons_self))).impI.enlarge
    (max_le le_rfl (cost (by change depth (G.imp X) ≤ _; simp only [G,X,depth]; omega))) le_rfl
  have e := g (s.fresh.push (X.imp .bot)) (b.lift.add _) (by simp only [depth]; omega)
    (take List.mem_cons_self)
  have t := ap (take (d:=0) (p:=X.imp .bot) List.mem_cons_self) (ap (extra _ u) e)
  exact t.impI.classical.allI.enlarge
    (max_le (max_le (max_le le_rfl (cost (by simp only [X,depth]; omega)))
      (cost (by dsimp only [X]; omega))) (cost (by simp only [depth,X]; omega)))
    (by simp only [height,guardCost,depth]; omega)

theorem Guard.dn (a : Guard p i k) : Guard (.imp (.imp p .bot) .bot) i k := by
  intro n Γ U σ s b bd h
  simp only [rename] at h
  simp only [depth] at bd
  have t := h.classical.enlarge (max_le le_rfl (cost (by rw [depth_rename]; omega))) le_rfl
  have u := a (s.push (rename σ p)) (b.add _) (by omega) (take List.mem_cons_self)
  exact pad (u.inlineProof t) (by simp only [guardCost,depth]; omega)

theorem Down.bot : Down (.bot : HF.Formula r) := fun _ _ _ h => pad h (Nat.zero_le _)
theorem Up.bot : Up (.bot : HF.Formula r) := fun _ _ _ h => pad h (Nat.zero_le _)
theorem Down.neg (a : Up p) : Down (p.imp .bot) := Down.imp a Down.bot
theorem Up.neg (a : Down p) : Up (p.imp .bot) := Up.imp a Up.bot
theorem Down.and (a : Down p) (b : Down q) : Down (andF p q) :=
  Down.neg (Up.imp a (Up.neg b))
theorem Up.and (a : Up p) (b : Up q) : Up (andF p q) :=
  Up.neg (Down.imp a (Down.neg b))
theorem Down.or (a : Down p) (b : Down q) : Down (orF p q) := Down.imp (Up.neg a) b
theorem Up.or (a : Up p) (b : Up q) : Up (orF p q) := Up.imp (Down.neg a) b
theorem Down.exists (g : Guard v 0 1) (a : Down v) : Down (ex v) :=
  Down.neg (Up.all g.dn (Up.neg a))
theorem Up.exists (a : Up v) : Up (ex v) := Up.neg (Down.all (Down.neg a))

structure Abs (p : HF.Formula r) : Prop where
  down : Down p
  up : Up p

theorem Abs.mem (i j : Fin r) : Abs (.mem i j) :=
  ⟨fun _ _ _ h => pad h (Nat.zero_le _), fun _ _ _ h => pad h (Nat.zero_le _)⟩
theorem Abs.eq (i j : Fin r) : Abs (.eq i j) :=
  ⟨fun _ _ _ h => pad h (Nat.zero_le _), fun _ _ _ h => pad h (Nat.zero_le _)⟩
theorem Abs.bot : Abs (.bot : HF.Formula r) := ⟨Down.bot, Up.bot⟩
theorem Abs.imp (a : Abs p) (b : Abs q) : Abs (p.imp q) := ⟨Down.imp a.up b.down,Up.imp a.down b.up⟩
theorem Abs.neg (a : Abs p) : Abs (p.imp .bot) := a.imp Abs.bot
theorem Abs.and (a : Abs p) (b : Abs q) : Abs (andF p q) := ⟨Down.and a.down b.down,Up.and a.up b.up⟩
theorem Abs.or (a : Abs p) (b : Abs q) : Abs (orF p q) := ⟨Down.or a.down b.down,Up.or a.up b.up⟩
theorem Abs.all (g : Guard (.imp v .bot) 0 1) (a : Abs v) : Abs (.all v) :=
  ⟨Down.all a.down,Up.all g a.up⟩
theorem Abs.exists (g : Guard v 0 1) (a : Abs v) : Abs (ex v) :=
  ⟨Down.exists g a.down,Up.exists a.up⟩

theorem Guard.mem (h : k ≤ j.val) : Guard (.mem i j) i k := by
  intro n Γ U σ s v _ t
  rw [rename] at t
  exact pad (s.below (v j h) t) (by simp only [guardCost,depth]; omega)

theorem Guard.eq (h : k ≤ j.val) : Guard (.eq i j) i k := by
  intro n Γ U σ s v _ t
  rw [rename] at t
  exact pad (ap (s.eq.mem (s.eq.symm t) (s.eq.refl U)) (v j h))
    (by simp only [guardCost,depth]; omega)

theorem Guard.left (g : Guard p i k) : Guard (andF p q) i k := by
  intro n Γ U σ s v bd t
  rw [depth_and] at bd
  rw [Line.rename_and] at t
  have u := t.left (cost (by rw [depth_and,depth_rename,depth_rename]; omega))
  have a := g (s.push _) (v.add _) (by omega) (take List.mem_cons_self)
  exact pad (a.inlineProof u) (by simp only [guardCost,depth_and]; omega)

theorem Guard.right (g : Guard q i k) : Guard (andF p q) i k := by
  intro n Γ U σ s v bd t
  rw [depth_and] at bd
  rw [Line.rename_and] at t
  have u := t.right (cost (by rw [depth_and,depth_rename,depth_rename]; omega))
  have a := g (s.push _) (v.add _) (by omega) (take List.mem_cons_self)
  exact pad (a.inlineProof u) (by simp only [guardCost,depth_and]; omega)

theorem Guard.exists (g : Guard v i.succ (k+1)) : Guard (ex v) i k := by
  intro n Γ U σ s b bd t
  rw [depth_ex] at bd
  rw [Line.rename_ex] at t
  have u := g (s.fresh.push _) (b.lift.add _) (by omega) (take List.mem_cons_self)
  exact pad (t.exE (q:=.mem (σ i) U) u
    (room (by rw [depth_ex,depth_rename]; omega)) (room (by rw [depth]; decide)))
    (by simp only [guardCost,depth_ex]; omega)

theorem Guard.antiLeft (g : Guard p i k) : Guard (.imp (.imp p q) .bot) i k := by
  intro n Γ U σ s v bd t
  simp only [rename] at t
  simp only [depth] at bd
  let P := rename σ p
  let Q := rename σ q
  let N := P.imp .bot
  have f := ap (extra P (take (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self))
    (take (d:=0) List.mem_cons_self)
  have l := depth_rename σ p
  have r := depth_rename σ q
  have a : Pr (N::Γ) (.imp P Q) 16 :=
    (extra (Q.imp .bot) f).impI.classical.impI.enlarge (r:=R)
      (by simp only [P,Q,price,R,depth]; omega) (by decide)
  have u := (ap (extra N t) a).impI.classical.enlarge (r:=R)
    (by simp only [N,P,depth,price,R]; omega) le_rfl
  have c := g (s.push _) (v.add _) (by omega) (take List.mem_cons_self)
  exact pad (c.inlineProof u) (by simp only [guardCost,depth]; omega)

theorem Guard.antiRight (g : Guard (.imp q .bot) i k) :
    Guard (.imp (.imp p q) .bot) i k := by
  intro n Γ U σ s v bd t
  simp only [rename] at t
  simp only [depth] at bd
  let P := rename σ p
  let Q := rename σ q
  have l := depth_rename σ p
  have r := depth_rename σ q
  have a : Pr (Q::Γ) (.imp P Q) 2 :=
    (extra P (take (d:=0) List.mem_cons_self)).impI.enlarge (r:=R)
      (by simp only [P,Q,price,R,depth]; omega) le_rfl
  have u := (ap (extra Q t) a).impI.enlarge (r:=R)
    (by simp only [Q,depth,price,R]; omega) le_rfl
  have c := g (s.push _) (v.add _) (by rw [depth,depth]; omega) (take List.mem_cons_self)
  exact pad (c.inlineProof u) (by simp only [guardCost,depth]; omega)

theorem Guard.antiAll (g : Guard (.imp v .bot) i.succ (k+1)) :
    Guard (.imp (.all v) .bot) i k := by
  intro n Γ U σ s b bd t
  simp only [rename] at t
  simp only [depth] at bd
  let N := (HF.Formula.mem (σ i) U).imp .bot
  let X := rename (push σ) v
  have a := g ((s.push N).fresh.push _) ((b.add N).lift.add _)
    (by rw [depth,depth]; omega) (take List.mem_cons_self)
  have nf : Pr ((N::Γ).map (rename Fin.succ)) (.imp (.mem (σ i).succ U.succ) .bot) 0 := (take (Γ:=N::Γ) (p:=N) (d:=0) List.mem_cons_self).subst Fin.succ
  have l := depth_rename (push σ) v
  have z := (ap (extra (X.imp .bot) nf) a).impI.classical.allI.enlarge (r:=R)
    (by simp only [X,price,R,depth]; omega) le_rfl
  exact (ap (extra N t) z).impI.classical.enlarge (r:=R)
    (by simp only [N,depth,price,R]; omega) (by simp only [guardCost,depth]; omega)

open private VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic

theorem Guard.or (a : Guard p i k) (b : Guard q i k) :
    Guard (orF p q) i k := by
  intro n Γ U σ s v bd t
  simp only [orF,VonNeumannArithmetic.neg,depth] at bd
  simp only [orF,VonNeumannArithmetic.neg,rename] at t
  let N := (HF.Formula.mem (σ i) U).imp .bot
  let P := rename σ p
  let Q := rename σ q
  have f : Pr (N::Γ) N 0 := take List.mem_cons_self
  have u := a ((s.push N).push P) ((v.add N).add _) (by omega) (take List.mem_cons_self)
  have l := depth_rename σ p
  have r := depth_rename σ q
  have w := (ap (extra P f) u).impI.enlarge (r:=R) (by simp only [P,price,R,depth]; omega) le_rfl
  have z := b ((s.push N).push Q) ((v.add N).add _) (by omega) (take List.mem_cons_self)
  have e := useAt (ap (extra N t) w) z (by change depth Q ≤ _; dsimp only [Q]; omega) (by rw [depth]; decide)
  exact (ap f e).impI.classical.enlarge (r:=R) (by simp only [N,depth,price,R]; omega)
    (by simp only [guardCost,orF,VonNeumannArithmetic.neg,depth]; omega)

theorem Guard.antiBoth (a : Guard p i k) (b : Guard q i k) :
    Guard (.imp (Superhuge.both p q) .bot) i k := by
  intro n Γ U σ s v bd t
  simp only [depth,Superhuge.both,depth_and] at bd
  rw [rename,Superhuge.both,Line.rename_and,rename,rename,rename] at t
  let N := (HF.Formula.mem (σ i) U).imp .bot
  let P := rename σ p
  let Q := rename σ q
  have f : Pr (N::Γ) N 0 := take List.mem_cons_self
  have u := a ((s.push N).push P) ((v.add N).add _) (by omega) (take List.mem_cons_self)
  have z := b ((s.push N).push Q) ((v.add N).add _) (by omega) (take List.mem_cons_self)
  have l := depth_rename σ p
  have r := depth_rename σ q
  have w := (extra (Q.imp .bot) (ap (extra P f) u)).impI.classical.impI.enlarge (r:=R)
    (by simp only [P,Q,price,R,depth]; omega) le_rfl
  have v' := (extra (P.imp .bot) (ap (extra Q f) z)).impI.classical.impI.enlarge (r:=R)
    (by simp only [P,Q,price,R,depth]; omega) le_rfl
  have e := w.andI v' (by simp only [P,Q,price,R,depth_and,depth]; omega)
  exact (ap (extra N t) e).impI.classical.enlarge (r:=R) (by simp only [N,depth,price,R]; omega)
    (by simp only [guardCost,Superhuge.both,depth_and,depth]; omega)

section
open Superhuge
open private Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion

def power (x b : Fin n) : HF.Formula n := .all (both (.mem 0 b.succ) (subset 0 x.succ))

theorem powerMap (f : Fin n → Fin m) : rename f (power x b) = power (f x) (f b) := rfl

theorem powerUse (h : Pr Γ (power x b) 24) (c : Pr Γ (subset a x) e) :
    Pr Γ (.mem a b) (max 50 e+1) := by
  have p : Pr Γ (both (.mem a b) (subset a x)) 26 :=
    specialize h a (of_decide_eq_true rfl)
  exact ap (p.right (of_decide_eq_true rfl)) c

theorem Assumptions.withPower (s : Assumptions Γ U) (l : Pr Γ (.mem x U) 24)
    (sz : depth P ≤ 1024)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Assumptions Δ (f U) → ∀ b, Pr Δ (.mem b (f U)) 24 → Pr Δ (power (f x) b) 24 →
      Pr Δ (rename f P) d) : Pr Γ P (d+180) := by
  have reg := s.region
  have sz₁ : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at reg sz₁
  have h₁ := reg.right (cost (sz₁.trans (by decide)))
  simp only [depth_and] at sz₁
  have sm : depth (andF (rename (fun _ => U) Line.powersF)
      (andF (rename (fun _ => U) Line.commonF) (rename (fun _ => U) Line.omegaF))) ≤ 1024 := by
    simp only [depth_and]; omega
  let p := andF (.mem 0 U.succ) (power x.succ 0)
  have h : Pr Γ (.imp (.mem x U) (ex p)) 50 :=
    specialize (h₁.left (cost sm)) x (of_decide_eq_true rfl)
  have a : Pr (p::Γ.map (rename Fin.succ)) p 0 := take List.mem_cons_self
  exact pad ((ap h l).exE (q:=P) (go (f:=Fin.succ) (fun _ i => .tail _ (List.mem_map_of_mem i))
    (s.fresh.push p) 0 (a.left (of_decide_eq_true rfl)) (a.right (of_decide_eq_true rfl)))
    (of_decide_eq_true rfl) (room sz)) (by omega)

theorem Assumptions.withCommon (s : Assumptions Γ U) (hx : Pr Γ (.mem x U) 0)
    (hy : Pr Γ (.mem y U) 0) (sz : depth P ≤ 1024)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      Assumptions Δ (f U) → ∀ b, Pr Δ (.mem b (f U)) 24 →
      Pr Δ (subset (f x) b) 48 → Pr Δ (subset (f y) b) 48 →
      Pr Δ (rename f P) d) : Pr Γ P (d+200) := by
  have reg := s.region
  have sz₁ : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at reg sz₁
  have h₁ := reg.right (cost (sz₁.trans (by decide)))
  simp only [depth_and] at sz₁
  have sm : depth (andF (rename (fun _ => U) Line.powersF)
      (andF (rename (fun _ => U) Line.commonF) (rename (fun _ => U) Line.omegaF))) ≤ 1024 := by
    simp only [depth_and]; omega
  let p := andF (.mem 0 U.succ) (andF (subset x.succ 0) (subset y.succ 0))
  have h : Pr Γ (.imp (.mem x U) (.imp (.mem y U) (ex p))) 76 :=
    ((((h₁.right (cost sm)).left
      (cost (by simp only [depth_and]; omega))).allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl
  have a : Pr (p::Γ.map (rename Fin.succ)) p 0 := take List.mem_cons_self
  have r := a.right (of_decide_eq_true rfl)
  exact pad ((ap (ap h hx) hy).exE (q:=P) (go (f:=Fin.succ) (fun _ i => .tail _ (List.mem_map_of_mem i))
    (s.fresh.push p) 0 (a.left (of_decide_eq_true rfl))
    (r.left (of_decide_eq_true rfl)) (r.right (of_decide_eq_true rfl)))
    (of_decide_eq_true rfl) (room sz)) (by omega)

theorem Assumptions.subset (s : Assumptions Γ U) (l : Pr Γ (.mem x U) 24)
    (q : Pr Γ (subset y x) d) : Pr Γ (.mem y U) (d+300) := by
  refine s.withPower (P:=.mem y U) (d:=d+120) l (by rw [depth]; decide) ?_
  intro m Δ f i t b h p
  have a := powerUse p (a:=f y) (move i q)
  exact pad (t.below h a) (by omega)

theorem Guard.subset (h : k ≤ j.val) : Guard (subset i j) i k := by
  intro n Γ U σ s v _ t
  exact pad (s.subset (pad (v j h) (by decide)) (y:=σ i) t) (by unfold guardCost; omega)
end

section
open Superhuge

theorem Assumptions.family (s : Assumptions Γ U) (l : Pr Γ (.mem x U) 0)
    (q : Pr Γ (.all (.imp (.mem 0 y.succ) (Superhuge.subset 0 x.succ))) d) :
    Pr Γ (.mem y U) (d+600) := by
  refine s.withPower (P:=.mem y U) (d:=d+420) (pad l (by decide)) (by rw [depth]; decide) ?_
  intro m Δ f i t b h p
  refine t.subset (y:=f y) (d:=d+120) h ?_
  let H := HF.Formula.mem 0 (f y).succ
  have r : Pr Δ (.all (.imp H (Superhuge.subset 0 (f x).succ))) d := move i q
  have a := ap (extra H (r.fresh.enlarge (r:=R) (of_decide_eq_true rfl) le_rfl))
    (take (d:=0) List.mem_cons_self)
  have pw : Pr (H::Δ.map (rename Fin.succ)) (power (f x).succ b.succ) 24 := extra H (p.subst Fin.succ)
  exact (powerUse pw a).impI.allI.enlarge (of_decide_eq_true rfl) (by omega)

theorem Guard.filter (h : k ≤ j.val) : Guard (ultrafilter i j) i k := by
  refine Guard.right (Guard.left ?_)
  intro n Γ U σ s v _ t
  have q : Pr Γ (.all (.imp (.mem 0 (σ i).succ)
    (andF (Superhuge.subset 0 (σ j).succ) (ex (.mem 0 1))))) 0 := t
  refine pad (s.family (y:=σ i) (d:=100) (v j h) ?_) (by unfold guardCost; omega)
  let H := HF.Formula.mem 0 (σ i).succ
  have a := ap (extra H (q.fresh.enlarge (r:=R) (of_decide_eq_true rfl) le_rfl))
    (take (d:=0) List.mem_cons_self)
  exact (a.left (of_decide_eq_true rfl)).impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem Guard.domain (h : k ≤ l.val) : Guard (Superhuge.domain i j l) i k := by
  intro n Γ U σ s v sm t
  have sz : depth (Superhuge.domain (σ i) (σ j) (σ l)) ≤ 500 :=
    (depth_rename σ (Superhuge.domain i j l)).le.trans sm
  have w : Pr Γ (Superhuge.domain (σ i) (σ j) (σ l)) 0 := t
  refine pad (s.family (y:=σ i) (d:=100) (v l h) ?_) (by unfold guardCost; omega)
  let H := HF.Formula.mem 0 (σ i).succ
  have q := w.fresh.enlarge (r:=R) (max_le le_rfl (cost (sz.trans (by decide)))) le_rfl
  rw [Superhuge.domain,depth] at sz
  have cut := q.left (cost (by unfold both at sz; omega))
  have a := ap (extra H cut) (take (d:=0) List.mem_cons_self)
  have proj := a.left (cost (by simp only [both,depth_and,depth] at sz ⊢; omega))
  exact proj.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)
end

section
open private Seed.Support.openOrdered Seed.Support.partsOf Seed.Support.scope Seed.Support.witnesses
  from Q5Bounds.Q5.Lower.Frontend.ForcingMeasureSupportPair

theorem guardCheap (p : HF.Formula r) : 50000 ≤ guardCost p := by unfold guardCost; omega

theorem Guard.doubleLeft (h : k ≤ l.val) : Guard (doubleton i j l) i k := by
  intro n Γ U σ s v _ t
  have u := s.eq.leftMem (x:=σ i) (y:=σ j) (z:=σ l) (pad t (by decide))
  exact pad (s.below (v l h) u) (of_decide_eq_true rfl)

theorem Guard.doubleRight (h : k ≤ l.val) : Guard (doubleton i j l) j k := by
  intro n Γ U σ s v _ t
  have u := s.eq.rightMem (x:=σ i) (y:=σ j) (z:=σ l) (pad t (by decide))
  exact pad (s.below (v l h) u) (of_decide_eq_true rfl)

theorem Abs.doubleton (i j l : Fin r) : Abs (doubleton i j l) := by
  have a := Abs.mem (0 : Fin (r+1)) l.succ
  have b := (Abs.eq (0 : Fin (r+1)) i.succ).or (Abs.eq 0 j.succ)
  exact Abs.all (Guard.antiBoth (Guard.mem (Nat.succ_pos _))
    (Guard.or (Guard.eq (Nat.succ_pos _)) (Guard.eq (Nat.succ_pos _))))
    ((a.imp b).and (b.imp a))

attribute [local irreducible] Guard in
theorem Abs.ordered (i j l : Fin r) : Abs (ordered i j l) := by
  unfold VonNeumannArithmetic.ordered
  exact Abs.exists (Guard.exists (i:=0) (k:=1) (Guard.right (Guard.right (Guard.doubleLeft
    (i:=1) (j:=0) (l:=l.succ.succ) (Nat.succ_le_succ (Nat.succ_pos l.val))))))
    (Abs.exists (Guard.right (Guard.right (Guard.doubleRight (i:=1) (j:=0) (l:=l.succ.succ) (Nat.succ_pos _))))
    ((Abs.doubleton _ _ _).and ((Abs.doubleton _ _ _).and (Abs.doubleton _ _ _))))

theorem Abs.entry (i j l : Fin r) : Abs (entry i j l) :=
  Abs.exists (Guard.right (Guard.mem (Nat.succ_pos _)))
    ((Abs.ordered _ _ _).and (Abs.mem _ _))

theorem Assumptions.row (s : Assumptions Γ U) (zOld : Pr Γ (.mem z U) 56)
    (ord : ordered x y z ∈ Γ) :
    Pr Γ (.mem x U) 240 ∧ Pr Γ (.mem y U) 240 := by
  have t : Assumptions (Seed.Support.scope Γ x y z) U.succ.succ := ((s.fresh.push (ex (Seed.Support.witnesses x y z))).fresh.push (Seed.Support.witnesses x y z))
  have so : Pr (Seed.Support.scope Γ x y z) (.mem z.succ.succ U.succ.succ) 56 := extra (Seed.Support.witnesses x y z) ((extra (ex (Seed.Support.witnesses x y z)) (zOld.subst Fin.succ)).subst Fin.succ)
  have parts := Seed.Support.partsOf (Γ:=Seed.Support.scope Γ x y z)
    (x:=x.succ.succ) (y:=y.succ.succ) (w:=z.succ.succ) (i:=1) (j:=0) List.mem_cons_self
  have head := t.below so (t.eq.rightMem parts.outer)
  have l := t.below head (t.eq.leftMem parts.both)
  have r := t.below head (t.eq.rightMem parts.both)
  exact ⟨pad (Seed.Support.openOrdered (p:=.mem x U) ord l (of_decide_eq_true rfl)) (by decide),
    pad (Seed.Support.openOrdered (p:=.mem y U) ord r (of_decide_eq_true rfl)) (by decide)⟩

theorem Guard.components (h : k ≤ i.val) (j l : Fin r) :
    Guard (entry i j l) j k ∧ Guard (entry i j l) l k := by
  have child : ∀ {n} {Γ : List (HF.Formula n)} {U : Fin n} {σ : Fin r → Fin n},
      Assumptions Γ U → Live Γ U σ k → Pr Γ (rename σ (entry i j l)) 0 →
      Pr Γ (andF (.mem (σ j) U) (.mem (σ l) U)) 440 := by
    intro n Γ U σ s b w
    let p := andF (ordered (σ j).succ (σ l).succ 0) (.mem 0 (σ i).succ)
    have e : Pr Γ (ex p) 0 := w
    have s' := s.fresh.push p
    have t : Pr (p::Γ.map (rename Fin.succ)) p 0 := take List.mem_cons_self
    have ord := t.left (of_decide_eq_true rfl)
    have m := t.right (of_decide_eq_true rfl)
    have z := s'.below (x:=(σ i).succ) (y:=0) (extra p ((b i h).subst Fin.succ)) m
    have row := (s'.push (ordered (σ j).succ (σ l).succ 0)).row (x:=(σ j).succ) (y:=(σ l).succ) (z:=0)
      (pad (extra _ z) (by decide)) List.mem_cons_self
    have a := (row.1.andI row.2 (of_decide_eq_true rfl)).inlineProof ord
    exact pad (e.exE (q:=andF (.mem (σ j) U) (.mem (σ l) U)) a
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  constructor
  · intro n Γ U σ s b _ w
    exact pad ((child s b w).left (of_decide_eq_true rfl)) ((show 440+24 ≤ 50000 by decide).trans (guardCheap _))
  · intro n Γ U σ s b _ w
    exact pad ((child s b w).right (of_decide_eq_true rfl)) ((show 440+24 ≤ 50000 by decide).trans (guardCheap _))

theorem Guard.first (h : k ≤ i.val) : Guard (entry i j l) j k :=
  (Guard.components h j l).1

theorem Guard.second (h : k ≤ i.val) : Guard (entry i j l) l k :=
  (Guard.components h j l).2
end

end Q5Bounds.Frontend.SetProof.Measure.Restrict
end
