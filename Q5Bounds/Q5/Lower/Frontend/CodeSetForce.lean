import Q5Bounds.Q5.Lower.Frontend.CodeSetSpecialise
import Q5Bounds.Q5.Lower.Frontend.CodeSetFinish

/-! # Forcing inside an open deduction in the pure language of sets

A site consists of the three slots naming the carrier, the order and
the domain of names. A new condition varies independently of these.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Force
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename)

variable {n m r s d e k : Nat} {Γ : List (HF.Formula n)}
    {Δ : List (HF.Formula m)} {a b : HF.Formula r}
    {p q : Fin n} {σ : Fin r → Fin n}

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

abbrev K : Nat := 2^256
abbrev B : Nat := 2^250
abbrev Pf (Γ : List (HF.Formula n)) (a : HF.Formula n) (d : Nat) := Deriv Γ a K d

structure Site (n : Nat) where
  carrier : Fin n
  order : Fin n
  names : Fin n

variable {w : Site n}

def Site.map (w : Site n) (f : Fin n → Fin m) : Site m :=
  ⟨f w.carrier, f w.order, f w.names⟩

def tr (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (a : HF.Formula r) :=
  Restricted.translate atomic a p w.carrier w.order w.names σ

def valid (w : Site n) (p : Fin n) := HF.Formula.mem p w.carrier
def edge (w : Site n) (q p : Fin n) := entry w.order q p
def named (w : Site n) (x : Fin n) := HF.Formula.mem x w.names

def extend (f : Fin n → Fin m) (Γ : List (HF.Formula n)) (Δ : List (HF.Formula m)) :=
  ∀ u ∈ Γ, rename f u ∈ Δ

theorem carry {f : Fin n → Fin m} (ι : extend f Γ Δ)
    {u : HF.Formula n} (a : Pf Γ u d) : Pf Δ (rename f u) d := by
  apply (a.subst f).weaken
  intro v hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact ι u hu

theorem carryTr {f : Fin n → Fin m} (ι : extend f Γ Δ)
    (a' : Pf Γ (tr w p σ a) d) : Pf Δ (tr (w.map f) (f p) (f ∘ σ) a) d := by
  have t := carry ι a'
  rw [tr,Line.Ground.renameTranslate] at t
  exact t

theorem comp {f : Fin n → Fin m} {g : Fin m → Fin s} {Λ : List (HF.Formula s)}
    (ι : extend f Γ Δ) (j : extend g Δ Λ) : extend (g ∘ f) Γ Λ := by
  intro u hu
  rw [← Line.rename_comp]
  exact j _ (ι u hu)

theorem priceTr (w : Site n) (p : Fin n) (σ : Fin r → Fin n) (h : depth a ≤ B+4) :
    price (tr w p σ a) ≤ K := by
  have d : depth (tr w p σ a) ≤ 86 + 4 * depth a := Line.Ground.depth_bound ..
  unfold price K
  unfold B at h
  omega

def below (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (σ : Fin r → Fin n)
    (a : HF.Formula r) :=
  tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) a ::
    edge (w.map Fin.succ) 0 p.succ :: valid (w.map Fin.succ) 0 :: Γ.map (rename Fin.succ)

def binder (Γ : List (HF.Formula n)) (w : Site n) :=
  named (w.map Fin.succ) 0 :: Γ.map (rename Fin.succ)

theorem intoBelow (Γ : List (HF.Formula n)) (w : Site n) (p : Fin n) (σ : Fin r → Fin n)
    (a : HF.Formula r) : extend Fin.succ Γ (below Γ w p σ a) := by
  intro u h
  exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem h)))

theorem intoBinder (Γ : List (HF.Formula n)) (w : Site n) :
    extend Fin.succ Γ (binder Γ w) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem impI (bound : depth (.imp a b) ≤ B+4)
    (h : Pf (below Γ w p σ a) (tr (w.map Fin.succ) 0 (Fin.succ ∘ σ) b) d) :
    Pf Γ (tr w p σ (.imp a b)) (d+10) := by
  have h₁ := priceTr w p σ bound
  rw [tr,Restricted.translate] at h₁ ⊢
  unfold below tr Site.map valid edge at h
  apply h.impI.impI.impI.allI.enlarge _ le_rfl
  simp only [price,depth] at h₁ ⊢
  omega

theorem allI {u : HF.Formula (r+1)} (bound : depth (.all u) ≤ B+4)
    (h : Pf (binder Γ w) (tr (w.map Fin.succ) p.succ (Fin.cases 0 (Fin.succ ∘ σ)) u) d) :
    Pf Γ (tr w p σ (.all u)) (d+6) := by
  have h₁ := priceTr w p σ bound
  rw [tr,Restricted.translate] at h₁ ⊢
  unfold binder tr Site.map named at h
  apply h.impI.allI.enlarge _ le_rfl
  simp only [price,depth] at h₁ ⊢
  omega

private theorem fill (t : Fin n) (σ : Fin r → Fin n) :
    atSlot t ∘ (Fin.succ ∘ σ) = σ := rfl

theorem mp (bound : depth (.imp a b) ≤ B+4)
    (f : Pf Γ (tr w p σ (.imp a b)) d)
    (v : Pf Γ (valid w q) e) (l : Pf Γ (edge w q p) e)
    (x : Pf Γ (tr w q σ a) e) : Pf Γ (tr w q σ b) (max d e + 5) := by
  have s := priceTr w p σ bound
  rw [tr,Restricted.translate] at s f
  have t := f.allE q
  simp only [rename,Line.Ground.renameTranslate,fill] at t
  apply (((t.mp v).mp l).mp x).enlarge
  · omega
  · omega

theorem allE {u : HF.Formula (r+1)} {x : Fin n} (bound : depth (.all u) ≤ B+4)
    (f : Pf Γ (tr w p σ (.all u)) d)
    (h : Pf Γ (named w x) e) :
    Pf Γ (tr w p (Fin.cases x σ) u) (max d e+3) := by
  have s := priceTr w p σ bound
  rw [tr,Restricted.translate] at s f
  have t := f.allE x
  have changeSlot : atSlot x ∘ Fin.cases 0 (Fin.succ ∘ σ) = Fin.cases x σ :=
    funext (Fin.cases rfl fun _ => rfl)
  simp only [rename,Line.Ground.renameTranslate,changeSlot] at t
  exact (t.mp h).enlarge (by omega) (by omega)

end Q5Bounds.Frontend.SetProof.Force
end
