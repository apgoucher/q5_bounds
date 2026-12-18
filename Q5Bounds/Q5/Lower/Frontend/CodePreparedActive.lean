import Q5Bounds.Q5.Lower.Frontend.CodePreparedDeny
import Q5Bounds.Q5.Lower.Frontend.CodeRowOpen

/-! # Activating the designated root from the header and arithmetic tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Source.Forcing Source.Forcing.Arithmetic.Test
open Children (D cap)
open Definable (pairAt reach head)
open SetArithmetic (two)
open private Line.rename_and Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private Children.headerPrice from Q5Bounds.Q5.Lower.Frontend.CodeRowOpen
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
    {x j : Fin n}

private theorem headerAt (h : D Γ (rename (three (s 2) (s 3) (s 5)) Line.headerF) d) :
    D Γ (Children.identifies s (s 2) (s 5)) (d+4) ∧
      depth (Children.identifies s (s 2) (s 5)) ≤ 900 := by
  have bound : depth Line.headerF ≤ 900 := by decide +kernel
  unfold Line.headerF at h bound
  obtain ⟨a,b,c⟩ := Children.headerPrice bound
  have t := (h.specialise (s 2) a).specialise (s 5) b
  have dep {k : Nat} (z : HF.Formula 5) (ρ : Fin 5 → Fin n)
      (_ : D Γ (rename ρ z) k) (low : depth z ≤ 900) : depth (rename ρ z) ≤ 900 :=
    (depth_rename ρ z).le.trans low
  exact ⟨t,dep _ _ t c⟩

private theorem reverseHeader {a b c e : HF.Formula n}
    (h : D Γ (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) (d+4))
    (sm : depth (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) ≤ 900)
    (u : D Γ c d) (v : D Γ e d) : D Γ a (d+53) ∧ D Γ b (d+53) := by
  have r : price (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) ≤ cap ∧
      price (andF a b) ≤ cap ∧ price (andF c e) ≤ cap := by
    simp only [price,depth_and,depth,cap] at sm ⊢
    omega
  have t : D Γ (andF a b) (d+29) :=
    ((h.right r.1).mp (u.andI v r.2.2)).enlarge (max_le le_rfl le_rfl) (by omega)
  exact ⟨t.left r.2.1,t.right r.2.1⟩

private theorem numericClosed (h : D Γ (rename (fun _ => s 2) Line.closedF) d)
    (num : D Γ (VonNeumannArithmetic.number x) d) : D Γ (.mem x (s 2)) (d+51) := by
  have h₁ : price Line.closedF ≤ cap := by decide +kernel
  have h₂ : price (.all (.imp (VonNeumannArithmetic.number (0 : Fin 2)) (.mem 0 1))) ≤ cap :=
    by decide +kernel
  have field {a b c : HF.Formula 1} {ρ : Fin 1 → Fin n}
      (g : D Γ (rename ρ (andF a (andF b c))) d)
      (room : price (andF a (andF b c)) ≤ cap) : D Γ (rename ρ b) (d+48) := by
    rw [Line.rename_and,Line.rename_and] at g
    apply Deriv.left (Deriv.right g _) _
    all_goals
      simp only [price,depth_and,depth_rename] at room ⊢
      omega
  unfold Line.closedF at h h₁
  have ready := (field h h₁).specialise x h₂
  rw [rename,Line.rename_number] at ready
  exact (ready.mp num).enlarge (max_le le_rfl le_rfl) (by omega)

/-- No previous-line induction is needed at the chosen row. Both
existential witnesses in the replay formula come from the header. -/
theorem activate
    (header : D Γ (rename (three (s 2) (s 3) (s 5)) Line.headerF) d)
    (closed : D Γ (rename (fun _ => s 2) Line.closedF) d)
    (reflU : D Γ (.eq (s 2) (s 2)) d) (reflI : D Γ (.eq (s 5) (s 5)) d)
    (ni : D Γ (VonNeumannArithmetic.number (s 5)) d)
    (nj : D Γ (VonNeumannArithmetic.number j) d)
    (nx : D Γ (VonNeumannArithmetic.number x) d)
    (path : D Γ (pairAt reach (s 5) (s 5)) d)
    (shape : D Γ (pairAt head (s 5) j) d) :
    D Γ (Children.active s (s 5) j x) (d+221) := by
  have h := headerAt (s:=s) header
  obtain ⟨table,key⟩ := reverseHeader h.1 h.2 reflU reflI
  have assign := numericClosed (s:=s) closed nx
  have up {u : HF.Formula n} (t : D Γ u d) : D Γ u (d+53) :=
    t.enlarge le_rfl (by omega)
  have det : Children.Details Γ s (s 5) j x (s 2) (s 5) (d+53) :=
    ⟨table,key,assign.enlarge le_rfl (by omega),up path,up shape⟩
  exact det.activate (up ni) (up nj)

/-- The first slot is unused by the book, and is set to the root. -/
def slots : Fin 6 → Fin 7 := Fin.cases 3 (Atomic.five 6 0 1 2 3)

structure Parts (Γ : List (HF.Formula 7)) (d : Nat) : Prop where
  checked : D Γ (rename (fun _ => 6) Line.acceptable) d
  ni : D Γ (VonNeumannArithmetic.number 3) d
  nj : D Γ (VonNeumannArithmetic.number 4) d
  nx : D Γ (VonNeumannArithmetic.number 5) d
  path : D Γ (pairAt reach 3 3) d
  shape : D Γ (pairAt head 3 4) d
  request : D Γ (pairAt Line.requestRoot 6 3) d
  header : D Γ (rename (three 0 1 3) Line.headerF) d
  terms : D Γ (rename (two 0 2) Line.termsF) d
  diagram : D Γ (rename (three 0 1 2) Line.diagramF) d
  closed : D Γ (rename (fun _ => 0) Line.closedF) d
  theory : D Γ (rename (two 0 1) Line.theoryF) d
  reflU : D Γ (.eq 0 0) d
  reflI : D Γ (.eq 3 3) d

private def Partial (Γ : List (HF.Formula n)) (a : HF.Formula n) (d e : Nat) :=
  price a ≤ cap → D Γ a (d+e)

private theorem single {a : HF.Formula n} (h : D Γ a d) : Partial Γ a d 0 := fun _ => h

private theorem join {a b : HF.Formula n} {e k : Nat}
    (h : Partial Γ a d e) (g : Partial Γ b d k) :
    Partial Γ (andF a b) d (max e k+24) := by
  intro p
  have sm : price a ≤ cap ∧ price b ≤ cap := by
    simp only [price,depth_and] at p ⊢
    omega
  exact ((h sm.1).andI (g sm.2) p).enlarge le_rfl (by omega)

variable {Λ : List (HF.Formula 7)}

private theorem childRoom (s : Fin 6 → Fin n) : price (Children.book s) ≤ cap := by
  have b := Line.book_depth
  rw [price,Children.book,depth_rename]
  unfold cap
  omega

private theorem makeBook (h : Parts Λ d) :
    D Λ (Children.book slots) (d+144) := by
  have a : Partial Λ (Children.book slots) d 144 := by
    unfold Children.book Line.bookF
    simp only [Line.rename_and,Line.rename_number,Children.renamePairAt,Line.rename_comp,
      SetArithmetic.two_map,SetArithmetic.three_map]
    exact join (single h.ni) (join (single h.request) (join (single h.header)
      (join (single h.terms) (join (single h.diagram) (join (single h.closed) (single h.theory))))))
  exact a (childRoom slots)

private theorem makeActive (h : Parts Λ d) :
    D Λ (Children.active slots 3 4 5) (d+221) :=
  activate (s:=slots) h.header h.closed h.reflU h.reflI h.ni h.nj h.nx h.path h.shape

theorem bookEq : book = andF (Children.screen slots)
    (andF (Children.book slots) (Children.active slots 3 4 5)) := by
  simp only [book,premise,Line.rename_and,Line.rename_comp,Atomic.mapFive,Decoder.four_map]
  rfl

theorem bookSmall : depth book ≤ 2^245+970 := by
  have h := Row.lineDepth
  rw [Line.Ground.lineF,depth_rename,depth] at h
  rw [book,depth_rename]
  omega

private theorem combine {a b c u : HF.Formula n} (eq : u = andF a (andF b c))
    (sm : depth u ≤ 2^245+970)
    (x : D Γ a d) (y : D Γ b (d+144)) (z : D Γ c (d+221)) :
    D Γ u (d+269) := by
  subst u
  have h : Partial Γ (andF a (andF b c)) (d+221) 48 :=
    join (single (x.enlarge le_rfl (by omega)))
      (join (single (y.enlarge le_rfl (by omega))) (single z))
  exact h (by unfold price cap; omega)

theorem Parts.root (h : Parts Λ d) : D Λ book (d+269) :=
  combine bookEq bookSmall h.checked (makeBook h) (makeActive h)

end Q5Bounds.Frontend.SetProof.Prepared
end
