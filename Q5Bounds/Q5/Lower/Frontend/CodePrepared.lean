import Q5Bounds.Q5.Lower.Frontend.CodePreparedDeny

/-! # Ground extraction of the prepared verifier row

The initial condition is chosen together with a site and its checked
input. The six other names are quantified inside the forcing test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Line.Ground (premise readout)
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
open private Search.orderDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {x z p : Fin n}
    {Ω : List (HF.Formula 1)}

def location : Site 6 := ⟨1,2,3⟩

def seed : HF.Formula 6 :=
  andF (siteAt location) <| andF (inputAt 4 5) <| andF (valid location 0) <|
  andF (named location 4) (tr location 0 (fun _ => 4) success)

def initial := telescope 1 5 seed

private theorem siteDepth (w : Site n) : depth (siteAt w) ≤ 760 :=
  (depth_rename _ _).le.trans Search.orderDepth

private theorem seedDepth : depth seed ≤ 2^253 := by
  have h : depth (tr location 0 (fun _ => 4) success) ≤ 86+4*depth success :=
    Line.Ground.depth_bound ..
  have a := siteDepth location
  have b : depth (inputAt (4 : Fin 6) 5) ≤ 430 :=
    (depth_rename _ _).le.trans GraphKit.Checks.small
  have c : depth (valid location 0) ≤ 1 := by decide
  have e : depth (named location 4) ≤ 1 := by decide
  have sm := successDepth
  unfold B at sm
  rw [seed,depth_and,depth_and,depth_and,depth_and]
  omega

private theorem fivePrice {u : HF.Formula 6} (a : depth u ≤ 2^253) :
    price (telescope 1 5 u)+64 ≤ K := by
  rw [price,telescopeDepth]
  unfold K
  omega

theorem initialPrice : price (telescope 1 5 seed)+64 ≤ K := fivePrice (u:=seed) seedDepth

private theorem rankRename {u : HF.Formula 1} (z : Fin n)
    (sm : price u+128 ≤ K) : price (rename (fun _ => z) u)+128 ≤ K := by
  rwa [price,depth_rename]

private theorem goalPrice (z : Fin n) : price (goal z)+128 ≤ K :=
  rankRename z Prepare.blockPrice

private theorem raa {u : HF.Formula n} (h : Pf (N u :: Γ) .bot d)
    (sm : price u+128 ≤ K) : Pf Γ u (d+10) := by
  apply h.impI.classical.enlarge _ le_rfl
  simp only [price,depth] at sm ⊢
  omega

private theorem weaken {u : HF.Formula n} (v : HF.Formula n) (h : Pf Γ u d) :
    Pf (v :: Γ) u d := h.weaken (fun _ t => .tail _ t)

/-- The denial forces the forbidden universal at the initial condition.
Reflexivity is the only comparison needed to apply its forced negation. -/
theorem extract (laws : Force.Laws (N (goal z) :: Γ) w)
    (site : Pf Γ (siteAt w) T) (check : Pf Γ (inputAt x z) T)
    (v : Pf Γ (valid w p) T) (live : Pf Γ (named w x) T)
    (yes : Pf Γ (tr w p (fun _ => x) success) T) :
    Pf Γ (goal z) (descent+372) := by
  have b : Denial (N (goal z) :: Γ) w z (r:=0) (fun _ => x) :=
    ⟨laws,weaken _ site,weaken _ check,fun _ => weaken _ live,get List.mem_cons_self⟩
  have u := deny b p
  have vp := weaken (N (goal z)) v
  have eq := Force.self laws vp
  have bad := Force.mp (a:=noneAtRoot) (b:=.bot)
    (successDepth.trans (Nat.le_add_right _ 4)) (weaken (N (goal z)) yes)
    (pad vp (by decide : T ≤ descent+357)) (pad eq (by decide)) u
  exact pad (raa bad (goalPrice _)) (by decide)

private def context (Ω : List (HF.Formula 1)) :=
  seed :: (Line.acceptable :: Ω).map (rename (shiftSlots 1 5))

private def point : Fin 12 → Fin 6 := fun i => ⟨min i.val 5,by omega⟩

private theorem specialize (h : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩) :
    Force.Laws (N (goal 5) :: siteAt location :: context Ω) location := by
  have ι : Force.extend point (Prepare.site :: raised Ω)
      (N (goal 5) :: siteAt location :: context Ω) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact .tail _ List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have eq : point ∘ (fun _ : Fin 1 => Fin.last 11) = shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,eq]
      exact .tail _ (.tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha))))
  intro m Δ f j
  exact h (Force.comp ι j)

private structure Paid (Γ : List (HF.Formula n)) (u : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ u d
  cap : price u ≤ K

private theorem Paid.split {u v : HF.Formula n} (h : Paid Γ (andF u v) d) :
    Paid Γ u (d+24) ∧ Paid Γ v (d+24) := by
  have a := h.cap
  rw [price,depth_and] at a
  exact ⟨⟨h.pf.left h.cap,by unfold price; omega⟩,⟨h.pf.right h.cap,by unfold price; omega⟩⟩

private theorem pay {u : HF.Formula n} (h : Paid Γ u d) (le : d ≤ T) : Pf Γ u T :=
  pad h.pf le

private theorem cutSite (h : Pf Γ (siteAt w) T)
    (g : Pf (siteAt w :: Γ) (goal z) (descent+372)) : Pf Γ (goal z) (descent+375) := by
  apply (h.cut g).enlarge _ (by decide)
  have a := goalPrice z
  have b := siteDepth w
  rw [price] at a
  rw [price,depth]
  unfold K at *
  omega

private theorem fiveFields {a b c e g : HF.Formula n}
    (sm : depth (andF a (andF b (andF c (andF e g)))) ≤ 2^253)
    (i : andF a (andF b (andF c (andF e g))) ∈ Γ) :
    Pf Γ a T ∧ Pf Γ b T ∧ Pf Γ c T ∧ Pf Γ e T ∧ Pf Γ g T := by
  have h := Paid.mk (get (d:=0) i)
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 sm) 24).trans (by decide))
  obtain ⟨a,h⟩ := Paid.split h
  obtain ⟨b,h⟩ := Paid.split h
  obtain ⟨c,h⟩ := Paid.split h
  obtain ⟨e,g⟩ := Paid.split h
  exact ⟨pay a (by decide),pay b (by decide),pay c (by decide),pay e (by decide),pay g (by decide)⟩

private theorem openSeed (laws : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩) :
    Pf (context Ω) (goal 5) (descent+375) := by
  have h := fiveFields (Γ:=context Ω) seedDepth List.mem_cons_self
  exact cutSite (z:=5) (w:=location) h.1
    (extract (p:=0) (x:=4) (specialize laws) (get List.mem_cons_self)
      (weaken _ h.2.1) (weaken _ h.2.2.1)
      (weaken _ h.2.2.2.1) (weaken _ h.2.2.2.2))

private theorem finish {u : HF.Formula 6} {v : HF.Formula 1} {Θ : List (HF.Formula 1)}
    (start : Pf Θ (telescope 1 5 u) (2^253-1024))
    (body : Pf (u :: Θ.map (rename (shiftSlots 1 5))) (rename (fun _ => 5) v) (descent+375))
    (sm : price (telescope 1 5 u)+64 ≤ K) (sv : price v+128 ≤ K) :
    Pf Θ v (2^253) := by
  have e : (fun _ : Fin 1 => (5 : Fin 6)) = shiftSlots 1 5 :=
    funext (Fin.cases rfl fun i => i.elim0)
  rw [e] at body
  exact pad (openBlock (n:=1) (m:=5) (u:=u) start body sm
    ((Nat.add_le_add_left (by decide : 64 ≤ 128) _).trans sv)) (by decide)

/-- Reduce the prepared-block premise of the verifier theorem to a
single forced assertion about the checked input at a chosen site. -/
theorem core (laws : Force.Laws (Prepare.site :: raised Ω) ⟨1,2,3⟩)
    (start : Deriv (Line.acceptable :: Ω) initial (2^256) (2^253-1024)) :
    Deriv (Line.acceptable :: Ω) (Prepare.eleven Prepare.prepared) (2^256) (2^253) :=
  finish (u:=seed) start (openSeed laws) initialPrice Prepare.blockPrice

end Q5Bounds.Frontend.SetProof.Prepared
end
