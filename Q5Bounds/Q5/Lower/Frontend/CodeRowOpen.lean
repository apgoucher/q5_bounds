import Q5Bounds.Q5.Lower.Frontend.CodeRowActive

/-! # The two witnesses of an ordinary non-theory row

The first two slots after opening are the value and key of the
non-numeric decoder entry. The header identifies these with the
designated root and universe while both slots remain available.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
open private Line.book_depth from Q5Bounds.Q5.Lower.Frontend.CodeLineDepth
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

namespace Children

private theorem third {x y z w : HF.Formula m} {ρ : Fin m → Fin n}
    (h : D Γ (rename ρ (andF x (andF y (andF z w)))) 0)
    (b : depth (andF x (andF y (andF z w))) ≤ 950) :
    D Γ (rename ρ z) 72 := by
  rw [Line.rename_and,Line.rename_and,Line.rename_and] at h
  apply Deriv.left (Deriv.right (Deriv.right h _) _)
  all_goals
    simp only [price,depth_and,depth_rename,cap] at b ⊢
    omega

theorem Frame.headerField (f : Frame Γ s) :
    D Γ (rename (three (s 2) (s 3) (s 5)) Line.headerF) 72 := by
  have h := f.valid
  unfold book Line.bookF at h
  have t := third h Line.book_depth
  rw [Line.rename_comp,SetArithmetic.three_map] at t
  exact t

def keyAt (s : Fin 6 → Fin n) (u v : Fin n) :=
  andF (entry (s 3) u v) ((VonNeumannArithmetic.number u).imp .bot)

def roots (s : Fin 6 → Fin n) (u v : Fin n) :=
  andF (.eq u (s 2)) (.eq v (s 5))

def identifies (s : Fin 6 → Fin n) (u v : Fin n) :=
  andF ((keyAt s u v).imp (roots s u v)) ((roots s u v).imp (keyAt s u v))

private theorem headerPrice {z : HF.Formula 5}
    (h : depth (.all (.all z)) ≤ 900) :
    price (.all (.all z)) ≤ cap ∧ price (.all z) ≤ cap ∧ depth z ≤ 900 := by
  simp only [price,depth,cap] at h ⊢
  omega

theorem Frame.headerAt (f : Frame Γ s) (u v : Fin n) :
    D Γ (identifies s u v) 76 ∧ depth (identifies s u v) ≤ 900 := by
  have bound : depth Line.headerF ≤ 900 := by decide +kernel
  have h := f.headerField
  unfold Line.headerF at h bound
  obtain ⟨a,b,c⟩ := headerPrice bound
  have t := (h.specialise u a).specialise v b
  have dep {k : Nat} (z : HF.Formula 5) (ρ : Fin 5 → Fin n)
      (_ : D Γ (rename ρ z) k) (low : depth z ≤ 900) : depth (rename ρ z) ≤ 900 :=
    (depth_rename ρ z).le.trans low
  exact ⟨t,dep _ _ t c⟩

private theorem identify {a b c e : HF.Formula n}
    (h : D Γ (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) 76)
    (bound : depth (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) ≤ 900)
    (u : D Γ a d) (v : D Γ b d) :
    D Γ c (max 100 (d+24)+25) ∧ D Γ e (max 100 (d+24)+25) := by
  have r : price (andF ((andF a b).imp (andF c e)) ((andF c e).imp (andF a b))) ≤ cap ∧
      price (andF a b) ≤ cap ∧ price (andF c e) ≤ cap := by
    simp only [price,depth_and,depth,cap] at bound ⊢
    omega
  have t := ((h.left r.1).mp (u.andI v r.2.1)).enlarge (max_le le_rfl le_rfl) le_rfl
  rw [max_self] at t
  exact ⟨t.left r.2.2,t.right r.2.2⟩

theorem Frame.identifyEntry {i a σ u v : Fin n}
    (f : Frame Γ s) (h : Details Γ s i a σ u v d) :
    D Γ (.eq u (s 2)) (max 100 (d+24)+25) ∧ D Γ (.eq v (s 5)) (max 100 (d+24)+25) :=
  identify (f.headerAt u v).1 (f.headerAt u v).2 h.table h.key

end Children

namespace Row
open Children (D slots lift)

def opened (Ξ : List (HF.Formula 5)) :=
  Children.opened (other Ξ) (Children.body slots 2 1 0)

def placement : Fin 6 → Fin 10 := lift ∘ slots

theorem frame (Ξ : List (HF.Formula 5)) : Children.Frame (opened Ξ) placement := by
  apply (Children.rowFrame Ξ).map (ι:=lift)
  intro z hz
  exact Children.intoOpened (other Ξ) (Children.body slots 2 1 0) z (.tail _ hz)

theorem details (Ξ : List (HF.Formula 5)) :
    Children.Details (opened Ξ) placement 4 3 2 1 0 96 :=
  Children.openedDetails (other Ξ) slots 2 1 0

theorem header (Ξ : List (HF.Formula 5)) :
    D (opened Ξ) (.eq 1 6) 145 ∧ D (opened Ξ) (.eq 0 9) 145 :=
  (frame Ξ).identifyEntry (details Ξ)

private theorem current (Ξ : List (HF.Formula 5)) :
    D (other Ξ) (Children.active slots 2 1 0) 0 := by
  rw [← activeEq]
  exact (Deriv.hyp (.tail _ List.mem_cons_self)).enlarge (Nat.zero_le _) le_rfl

private theorem carry {Ξ : List (HF.Formula 5)} {p : HF.Formula 8}
    (h : D (other Ξ) p d) : D (opened Ξ) (rename lift p) d := by
  apply (h.subst lift).weaken
  intro u hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  exact Children.intoOpened (other Ξ) (Children.body slots 2 1 0) z hz

theorem numeric (Ξ : List (HF.Formula 5)) :
    D (opened Ξ) (VonNeumannArithmetic.number 4) 24 ∧
    D (opened Ξ) (VonNeumannArithmetic.number 3) 48 := by
  obtain ⟨u,v⟩ := Children.numbers (current Ξ)
  have a := carry u
  have b := carry v
  rw [Line.rename_number] at a b
  exact ⟨a,b⟩

theorem nonTheory (Ξ : List (HF.Formula 5)) :
    D (opened Ξ) ((Children.theoryTag 4).imp .bot) 0 := by
  have h : D (other Ξ) (tag.imp .bot) 0 :=
    (Deriv.hyp List.mem_cons_self).enlarge (Nat.zero_le _) le_rfl
  have t := carry h
  rw [rename,tag,Children.theoryTag,Line.rename_comp,rename] at t
  exact t

theorem ofOpened {Ξ : List (HF.Formula 5)}
    (b : D (opened Ξ) (Children.answer placement 3 2) (H-112)) :
    Deriv (context Ξ) response K H := by
  apply ofOther
  have t : D (opened Ξ) (rename lift response) (H-112) := by
    rw [responseEq,Children.answer,Line.rename_comp,Decoder.four_map]
    exact b
  exact (Children.withRow (current Ξ) responseDepth t).enlarge le_rfl (by decide)

end Row
end Q5Bounds.Frontend.SetProof
end
