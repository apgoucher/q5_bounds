import Q5Bounds.Q5.Lower.Frontend.CodePrepared
import Q5Bounds.Q5.Lower.Frontend.CodePreparedInside
import Q5Bounds.Q5.Lower.Frontend.CodeSetForceLogic
import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply
import Q5Bounds.Q5.Lower.Frontend.CodeFoundationEquality

/-! # Using the internal derivation at the chosen condition -/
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
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private point fiveFields fivePrice siteDepth seedDepth
  from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

variable {n d : Nat} {Γ : List (HF.Formula n)} {p : Fin n} {w : Site n}
    {Ω Δ : List (HF.Formula 1)} {G : HF.Formula 1} {R : HF.Formula 6}

/-- R records the facts about the chosen condition, for example the
two inclusions for the projected filters. Its proof is part of the
ground existential premise. -/
def bearing (R : HF.Formula 6) : HF.Formula 6 :=
  andF (siteAt location) <| andF (inputAt 4 5) <| andF (valid location 0) <|
  andF (named location 4) R

def chosen (R : HF.Formula 6) := telescope 1 5 (bearing R)

def ground (Ω : List (HF.Formula 1)) (R : HF.Formula 6) :=
  bearing R :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 5))

def localAt (Ω : List (HF.Formula 1)) (R : HF.Formula 6) :=
  siteAt location :: ground Ω R

def checkSlots : Fin 1 → Fin 6 := fun _ => 4

private theorem atLocation (L : Foundation.Data (Prepare.site :: raised Ω) ⟨1,2,3⟩) :
    Foundation.Data (localAt Ω R) location := by
  have ι : Force.extend point (Prepare.site :: raised Ω) (localAt Ω R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have eq : point ∘ (fun _ : Fin 1 => Fin.last 11) = shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,eq]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha)))
  exact L.map ι

/-- Equality reflexivity is obtained from the site data in a fresh name
slot. It is paid even though it is used only on the two header slots. -/
private theorem reflexive (L : Foundation.Data Γ w) (v : Pf Γ (valid w p) T)
    (σ : Fin 1 → Fin n) : Pf Γ (tr w p σ (.all (.eq 0 0))) floorHeight := by
  have i := intoBinder Γ w
  have e := ap ((L.equal i).refl p.succ 0) (carryValid i v)
  exact pad (allI (Γ:=Γ) (u:=.eq 0 0) (w:=w) (σ:=σ) (p:=p) (by decide) e) (by decide)

private theorem inputDepth (bound : ∀ u ∈ Δ, depth u ≤ 2^246) :
    ∀ u ∈ inputs Δ, depth u ≤ 2^246 := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Line.acceptable_depth245.trans (by decide)
  rcases List.mem_cons.mp hu with rfl | hu
  · decide
  exact bound u hu

/-- The ordinary proof of the book, active row and conditional readout
is forced once. Each extra axiom still needs its own forced proof. -/
theorem Stages.force (h : Stages Δ G) (L : Foundation.Data Γ w)
    (v : Pf Γ (valid w p) T) (σ : Fin 1 → Fin n)
    (names : ∀ i, Pf Γ (named w (σ i)) T)
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (screen : Pf Γ (tr w p σ Line.acceptable) floorHeight)
    (facts : ∀ u ∈ Δ, Pf Γ (tr w p σ u) floorHeight) :
    Pf Γ (tr w p σ success) (116*2^246) := by
  apply forceBudget h.internal le_rfl le_rfl (inputDepth bound) L.order v names
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact screen
  rcases List.mem_cons.mp hu with rfl | hu
  · exact reflexive L v σ
  exact facts u hu

private theorem bearingSize (sm : depth R ≤ 2^252) : depth (bearing R) ≤ 2^253 := by
  have a := siteDepth location
  have b : depth (inputAt (4 : Fin 6) 5) ≤ 430 :=
    (depth_rename _ _).le.trans GraphKit.Checks.small
  have c : depth (valid location 0) ≤ 1 := by decide
  have e : depth (named location 4) ≤ 1 := by decide
  rw [bearing,depth_and,depth_and,depth_and,depth_and]
  omega

private theorem joinFive {a b c e g : HF.Formula n}
    (sm : depth (andF a (andF b (andF c (andF e g)))) ≤ 2^253)
    (x : Pf Γ a T) (y : Pf Γ b T) (z : Pf Γ c T) (t : Pf Γ e T)
    (h : Pf Γ g (116*2^246)) :
    Pf Γ (andF a (andF b (andF c (andF e g)))) (116*2^246+96) := by
  have rooms : price (andF a (andF b (andF c (andF e g)))) ≤ K ∧
      price (andF b (andF c (andF e g))) ≤ K ∧ price (andF c (andF e g)) ≤ K ∧
      price (andF e g) ≤ K := by
    simp only [price,depth_and,K] at sm ⊢
    omega
  exact pad (x.andI (y.andI (z.andI (t.andI h rooms.2.2.2) rooms.2.2.1) rooms.2.1)
    rooms.1) (by decide)

private theorem openSite (sm : depth R ≤ 2^252)
    (yes : Pf (localAt Ω R) (valid location 0) T →
      Pf (localAt Ω R) (named location 4) T →
      Pf (localAt Ω R) (tr location 0 checkSlots success) (116*2^246)) :
    Pf (ground Ω R) seed (T+(116*2^246+96)) := by
  have h := fiveFields (Γ:=ground Ω R) (bearingSize sm) List.mem_cons_self
  have take {u : HF.Formula 6} (a : Pf (ground Ω R) u T) : Pf (localAt Ω R) u T :=
    a.weaken fun _ i => .tail _ i
  have cond := take h.2.2.1
  have name := take h.2.2.2.1
  exact (joinFive seedDepth (take h.1) (take h.2.1) cond name (yes cond name)).inlineProof h.1

private theorem enclose {u v : HF.Formula 6} {Θ : List (HF.Formula 1)}
    (a : Pf Θ (telescope 1 5 u) (2^253-2048))
    (b : Pf (u :: Θ.map (rename (shiftSlots 1 5))) v (T+(116*2^246+96)))
    (su : price (telescope 1 5 u)+64 ≤ K) (sv : price (telescope 1 5 v)+64 ≤ K) :
    Pf Θ (telescope 1 5 v) (2^253-2040) := by
  rw [← renameId v] at b
  have c := closeBlock (r:=1) (m:=5) (f:=id) b ((Nat.le_add_right _ 64).trans sv)
  exact pad (openBlock (v:=telescope 1 5 v) a c su sv) (by decide)

/-- The sharper bound leaves room for a final cut on the rejection test. -/
theorem Stages.initialTight (h : Stages Δ G)
    (L : Foundation.Data (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (sm : depth R ≤ 2^252)
    (start : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (screen : Pf (localAt Ω R) (tr location 0 checkSlots Line.acceptable) floorHeight)
    (facts : ∀ u ∈ Δ, Pf (localAt Ω R) (tr location 0 checkSlots u) floorHeight) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-2040) := by
  apply enclose (u:=bearing R) (v:=seed) start _ (fivePrice (bearingSize sm)) initialPrice
  exact openSite sm fun v name =>
    h.force (atLocation L) v checkSlots (fun _ => name) bound screen facts

theorem Stages.initial (h : Stages Δ G)
    (L : Foundation.Data (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (sm : depth R ≤ 2^252)
    (start : Pf (Line.acceptable :: Ω) (chosen R) (2^253-2048))
    (bound : ∀ u ∈ Δ, depth u ≤ 2^246)
    (screen : Pf (localAt Ω R) (tr location 0 checkSlots Line.acceptable) floorHeight)
    (facts : ∀ u ∈ Δ, Pf (localAt Ω R) (tr location 0 checkSlots u) floorHeight) :
    Pf (Line.acceptable :: Ω) Prepared.initial (2^253-1024) := by
  exact pad (h.initialTight L sm start bound screen facts) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared
end
