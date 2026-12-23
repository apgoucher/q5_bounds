import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticParse

/-! # Preparing all three parse witnesses from closed arithmetic laws

Starting at the numerical input z, open the three pair decompositions
in order at z, its right component, then that component's left component.
Carry the earlier pair rows through these fresh slots. Finally take a
numerical empty set, use reflexivity of reach at the root, and close
the parsed block. Each split opens two witnesses for 99 height units,
and the empty witness uses another 48. None of the splits is required
to be unique. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (Term Formula lift up)
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_pair Line.rename_comp
  Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m k d e : Nat} {Γ : List (HF.Formula n)}
    {ρ : Fin m → Fin n} {x y z : Fin n} {s t : Term m}
    {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test.Definable (pairAt reach)
open Prepared (parsed telescope shiftSlots)
open private Prepared.parsedSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

abbrev budget := 2^244

def components (x y z : Fin n) := andF (number x) (andF (number y) (pairF x y z))
def unpair : HF.Formula 0 := .all (.imp (number 0) (ex (ex (components 1 0 2))))
def reflexive : HF.Formula 0 := .all (.imp (number 0) (pairAt reach 0 0))
def origin : HF.Formula 0 := ex (andF (number 0) (empty 0))

def Closed (Γ : List (HF.Formula n)) (u : HF.Formula 0) :=
  D Γ (rename Fin.elim0 u) budget

structure Rules (Γ : List (HF.Formula n)) : Prop where
  split : Closed Γ unpair
  path : Closed Γ reflexive
  zero : Closed Γ origin
  refl : D Γ (.all (.eq 0 0)) budget

variable {Δ : List (HF.Formula m)} {f : Fin n → Fin m}

private theorem carry (i : Force.extend f Γ Δ) (p₀ : D Γ p d) :
    D Δ (rename f p) d := by
  apply (p₀.subst f).weaken
  intro u j
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp j
  exact i _ h

private theorem Closed.map {u : HF.Formula 0} (a : Closed Γ u) (i : Force.extend f Γ Δ) :
    Closed Δ u := by
  have b := carry i a
  rw [Line.rename_comp,show f ∘ Fin.elim0 = Fin.elim0 from funext fun i => i.elim0] at b
  exact b

private theorem Rules.map (a : Rules Γ) (i : Force.extend f Γ Δ) :
    Rules Δ := ⟨a.split.map i,a.path.map i,a.zero.map i,carry i a.refl⟩

private theorem eliminate {u : HF.Formula 1}
    (a : Closed Γ (.all (.imp (number 0) u))) (sz : depth u ≤ 2000)
    (h : D Γ (number z) budget) :
    D Γ (rename (Fin.cases z Fin.elim0) u) (budget+3) := by
  unfold Closed at a
  have b := a.specialise z (by
    have sn : depth (number (0 : Fin 1)) ≤ 100 := by decide +kernel
    rw [price,depth,depth]
    unfold cap
    omega)
  rw [rename,Line.rename_number] at b
  exact (b.mp h).enlarge (max_le le_rfl le_rfl) (by omega)

open private Children.witnessDepth from Q5Bounds.Q5.Lower.Frontend.CodeRowActive

private theorem reachBound : depth (pairAt reach (0 : Fin 1) 0) ≤ 2000 := by
  have a := Children.witnessDepth (0 : Fin 1) 0 0 0 0 0
  rw [Children.witness,depth_and,depth_and,depth_and,depth_and] at a
  omega

private theorem Rules.reaches (a : Rules Γ) (h : D Γ (number z) budget) :
    D Γ (pairAt reach z z) (budget+3) := by
  have b := eliminate (u:=pairAt reach 0 0) a.path reachBound h
  rw [Children.renamePairAt] at b
  exact b

private theorem Rules.unpairAt (a : Rules Γ) (h : D Γ (number z) budget) :
    D Γ (telescope n 2 (components 1 0 z.succ.succ)) (budget+3) := by
  have b := eliminate (u:=ex (ex (components 1 0 2))) a.split (by decide +kernel) h
  rw [Line.rename_ex,Line.rename_ex,components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair] at b
  exact b

private structure Row (Γ : List (HF.Formula n)) (x y z : Fin n) : Prop where
  left : D Γ (number x) budget
  right : D Γ (number y) budget
  pair : D Γ (pairF x y z) budget

private theorem Row.map (a : Row Γ x y z) (i : Force.extend f Γ Δ) :
    Row Δ (f x) (f y) (f z) := by
  have t := carry i a.pair
  rw [Line.rename_pair] at t
  exact ⟨carry i a.left,carry i a.right,t⟩

private theorem componentSize (x y z : Fin n) : depth (components x y z) ≤ 2000 := by
  have h : depth (components (0 : Fin 3) 1 2) ≤ 2000 := by decide +kernel
  have s := depth_rename (SetArithmetic.three x y z) (components (0 : Fin 3) 1 2)
  rw [components,Line.rename_and,Line.rename_number,
    Line.rename_and,Line.rename_number,Line.rename_pair] at s
  exact s.le.trans h

private def target (z : Fin n) := rename (fun _ => z) (telescope 1 3 parsed)

private theorem room {u : HF.Formula 4} (a : depth u ≤ 2000) :
    price (rename (fun _ => z) (telescope 1 3 u))+64 ≤ cap := by
  rw [price,depth_rename,Prepared.telescopeDepth]
  unfold cap
  omega

private theorem openPair {w : Fin n} (a : Rules Γ) (h : D Γ (number z) budget)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → Rules Δ → ∀ {x y : Fin m},
      Row Δ x y (f z) → D Δ (target (f w)) (budget+d)) :
    D Γ (target w) (budget+(d+99)) := by
  let g := shiftSlots n 2
  let Ξ := components (1 : Fin (n+2)) 0 (g z) :: Γ.map (rename g)
  have i : Force.extend g Γ Ξ := fun _ j => .tail _ (List.mem_map_of_mem j)
  have b : D Ξ (components 1 0 (g z)) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have s := componentSize (1 : Fin (n+2)) 0 (g z)
  have t : price (components 1 0 (g z)) ≤ cap := by unfold price cap; omega
  have u : price (andF (number 0) (pairF 1 0 (g z))) ≤ cap := by
    rw [components,depth_and] at s
    unfold price cap
    omega
  have row : Row Ξ 1 0 (g z) := ⟨(b.left t).enlarge le_rfl (by decide),
    ((b.right t).left u).enlarge le_rfl (by decide),
    ((b.right t).right u).enlarge le_rfl (by decide)⟩
  have c : D Ξ (rename g (target w)) (budget+d) := by
    rw [target,Line.rename_comp]
    exact use i (a.map i) row
  apply (Prepared.openBlock (a.unpairAt h) c _ (room Prepared.parsedSize)).enlarge le_rfl
  · omega
  · rw [price,Prepared.telescopeDepth]
    have v := componentSize (1 : Fin (n+2)) 0 z.succ.succ
    unfold cap
    omega

private theorem openZero (a : Rules Γ)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → Rules Δ → ∀ {u : Fin m},
      D Δ (number u) budget → D Δ (empty u) budget → D Δ (target (f z)) (budget+411)) :
    D Γ (target z) (budget+459) := by
  let Ξ := andF (number (0 : Fin (n+1))) (empty 0) :: Γ.map (rename Fin.succ)
  have i : Force.extend Fin.succ Γ Ξ := fun _ h => .tail _ (List.mem_map_of_mem h)
  have b : D Ξ (andF (number 0) (empty 0)) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have t : price (ex (andF (number (0 : Fin (n+1))) (empty 0)))+64 ≤ cap := by
    change price (rename (Fin.elim0 : Fin 0 → Fin n) origin)+64 ≤ cap
    rw [price,depth_rename]
    decide +kernel
  have s : price (andF (number (0 : Fin (n+1))) (empty 0)) ≤ cap := by
    rw [price,depth_ex] at t
    unfold price
    omega
  have c : D Ξ (rename Fin.succ (target z)) (budget+411) := by
    rw [target,Line.rename_comp]
    exact use i (a.map i) ((b.left s).enlarge le_rfl (by decide))
      ((b.right s).enlarge le_rfl (by decide))
  have h : D Γ (ex (andF (number 0) (empty 0))) budget := a.zero
  exact (h.exE c t (room Prepared.parsedSize)).enlarge le_rfl (by decide)

private theorem finish {v r j a u h : Fin n} (s : Rules Γ)
    (outer : Row Γ v r z) (top : Row Γ h u r) (low : Row Γ j a h) :
    D Γ (target z) (budget+459) := by
  apply openZero s
  intro m Δ f i l e he ze
  have x := outer.map i
  have y := top.map i
  have t := low.map i
  have refl : ∀ v, D Δ (.eq v v) (budget+3) :=
    fun v => (l.refl.allE v).enlarge (max_le le_rfl (by simp only [price,depth]; decide)) (by decide)
  have pad : ∀ {p}, D Δ p budget → D Δ p (budget+3) :=
    fun {_} a => a.enlarge le_rfl (by decide)
  exact closeParsed (parsedAt refl (pad x.left) (pad x.right) (pad t.left)
    (pad y.right) (pad t.right) (pad he) (pad x.pair) (pad y.pair) (pad t.pair)
    (l.reaches x.right) (pad ze))

theorem parseAt (s : Rules Γ) (h : D Γ (number z) budget) :
    D Γ (rename (fun _ => z) (telescope 1 3 parsed)) (budget+756) := by
  apply openPair (d:=657) (w:=z) s h
  intro m₁ Δ₁ f₁ i₁ s₁ v r x
  apply openPair (d:=558) s₁ x.right
  intro m₂ Δ₂ f₂ i₂ s₂ t u y
  apply openPair (d:=459) s₂ y.left
  intro m₃ Δ₃ f₃ i₃ s₃ j a l
  exact finish s₃ ((x.map i₂).map i₃) (y.map i₃) l

private theorem atZero {Γ : List (HF.Formula 1)} (s : Rules Γ)
    (x : D Γ (number 0) budget) : D Γ (telescope 1 3 parsed) Prepared.stageCost := by
  have p := parseAt s x
  rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from
    funext (Fin.cases rfl fun i => i.elim0),renameId] at p
  exact p.enlarge le_rfl (by decide)

private theorem firstField {p q : HF.Formula n} (sm : depth (andF p q) ≤ 2^245)
    (a : D Γ (andF p q) 0) : D Γ p budget := by
  have h : price (andF p q) ≤ cap := by unfold price cap; omega
  exact (a.left h).enlarge le_rfl (by decide)

theorem parse {Λ : List (HF.Formula 1)}
    (h : Closed (Prepared.inputs Λ) unpair)
    (l : Closed (Prepared.inputs Λ) reflexive)
    (e : Closed (Prepared.inputs Λ) origin) :
    D (Prepared.inputs Λ) (telescope 1 3 parsed) Prepared.stageCost := by
  have a : D (Prepared.inputs Λ) Line.acceptable 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have r : Rules (Prepared.inputs Λ) := ⟨h,l,e,
    (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) (Nat.zero_le _)⟩
  have sm := Line.acceptable_depth245
  rw [Line.acceptable] at sm a
  exact atZero r (firstField sm a)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic
end
