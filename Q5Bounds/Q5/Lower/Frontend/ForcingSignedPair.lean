import Q5Bounds.Q5.Lower.Frontend.ForcingSignedReading
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedCut

/-! # Turning the two room computations into signed forcing readings -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open private twoMore from Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinTests

variable {F : Site n} {V Z W e q : Fin n} {a' : HF.Formula r} {σ τ : Fin r → Fin n}

def test (E : Site n) (U X Y p : Fin n) (σ : Fin r → Fin n) (a : HF.Formula r) :=
  rel (GraphKit.Table.run a) U (args E X Y p σ)

def value (u v : HF.Formula n) := andF (u.imp v) (v.imp u)

def result (E F : Site n) (U X Y V Z W e p q : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  andF (entry e.succ.succ 1 0)
    (andF (value (rename twoMore (test E U X Y p σ a)) (.mem E.carrier.succ.succ 1))
      (value (rename twoMore (test F V Z W q τ a)) (.mem F.carrier.succ.succ 0)))

def computation (E F : Site n) (U X Y V Z W e p q : Fin n)
    (σ τ : Fin r → Fin n) (a : HF.Formula r) :=
  ex (ex (result E F U X Y V Z W e p q σ τ a))

private theorem compose (s : depth u ≤ 2^240) (t : depth a ≤ 2^240)
    (x : Pf Γ (u.imp v) h) (y : Pf Γ (v.imp a) d) : Pf Γ (u.imp a) (max h d+4) := by
  have i : ∀ z ∈ Γ, z ∈ u :: Γ := fun _ l => .tail _ l
  have z := Force.ap (y.weaken i) (Force.ap (x.weaken i) (get (d:=0) List.mem_cons_self))
  apply z.impI.enlarge _ (by omega)
  simp only [price,K,depth]; omega

variable {Δ' : List (HF.Formula (n+2))}

private theorem transfer (x : Reading Γ u v k h) (sm : k ≤ 2^240)
    (i : Force.extend twoMore Γ Δ') (z : Fin (n+2)) (p : Fin n)
    (t : Pf Δ' (value (rename twoMore v) (.mem (twoMore p) z)) 48) :
    Pf Δ' (value (rename twoMore u) (.mem (twoMore p) z)) (max h 72+28) := by
  have a := x.left.trans sm
  have b := x.right.trans sm
  have cost : price (value (rename twoMore v) (.mem (twoMore p) z)) ≤ K := by
    simp only [price,K,value,depth_and,depth,depth_rename]; omega
  have l := compose (u:=rename twoMore u) (v:=rename twoMore v) (a:=.mem (twoMore p) z)
    ((depth_rename ..).le.trans a) (Nat.zero_le _)
    (carry i x.read) (t.left cost)
  have r := compose (u:=.mem (twoMore p) z) (v:=rename twoMore v) (a:=rename twoMore u)
    (Nat.zero_le _) ((depth_rename ..).le.trans a)
    (t.right cost) (carry i x.write)
  apply Force.pad (l.andI r _) (by omega)
  simp only [price,K,depth_and,depth,depth_rename]; omega

private theorem both {u v u' v' : HF.Formula n} (x : Reading Γ u v k h)
    (y : Reading Γ u' v' k h) (sm : k ≤ 2^240) (e p q : Fin n)
    (i : Force.extend twoMore Γ Δ')
    (t : Pf Δ' (andF (entry (twoMore e) 1 0)
      (andF (value (rename twoMore v) (.mem (twoMore p) 1))
        (value (rename twoMore v') (.mem (twoMore q) 0)))) 0) :
    Pf Δ' (andF (entry (twoMore e) 1 0)
      (andF (value (rename twoMore u) (.mem (twoMore p) 1))
        (value (rename twoMore u') (.mem (twoMore q) 0)))) (max h 72+76) := by
  have a := x.left.trans sm
  have b := x.right.trans sm
  have c := y.left.trans sm
  have d := y.right.trans sm
  have fe : depth (entry (twoMore e) 1 0) = 24 := rfl
  have out := t.left (by simp only [price,K,value,depth_and,depth,depth_rename,fe]; omega)
  have pair := t.right (by simp only [price,K,value,depth_and,depth,depth_rename,fe]; omega)
  have l := transfer x sm i 1 p (pair.left (by
    simp only [price,K,value,depth_and,depth,depth_rename]; omega))
  have r := transfer y sm i 0 q (pair.right (by
    simp only [price,K,value,depth_and,depth,depth_rename]; omega))
  have z := l.andI r (by simp only [price,K,value,depth_and,depth,depth_rename]; omega)
  exact Force.pad (out.andI z (by simp only [price,K,value,depth_and,depth,depth_rename,fe]; omega))
    (by omega)

private theorem exMap {A B : HF.Formula (n+2)} (a : depth A ≤ 2^244)
    (b : depth B ≤ 2^244) (t : Pf Γ (ex (ex A)) d)
    (go : ∀ {Δ : List (HF.Formula (n+2))}, Force.extend twoMore Γ Δ →
      Pf Δ A 0 → Pf Δ B h) : Pf Γ (ex (ex B)) (max d h + 120) := by
  let Λ := ex A :: Γ.map (rename Fin.succ)
  have i := Order.added (ex A) Γ
  have j := Order.added A Λ
  have y := go (Force.comp i j) (get List.mem_cons_self)
  have y' := y.exFresh (by simp only [price,depth_ex,K]; omega)
  have w : Pf Λ (ex A) 0 := get List.mem_cons_self
  have z := w.exE (q:=ex B) y' (by simp only [price,K,depth_ex]; omega)
    (by simp only [price,K,depth_ex]; omega)
  have z' := z.exFresh (by simp only [price,K,depth_ex]; omega)
  exact Force.pad (t.exE (q:=ex (ex B)) z' (by simp only [price,K,depth_ex]; omega)
    (by simp only [price,K,depth_ex]; omega)) (by omega)

theorem evaluatedFrom (sm : depth a' ≤ 2^220+1) (paid : 2 ≤ h)
    (g : Room Γ E U X Y h) (g' : Room Γ F V Z W h)
    (vp : Pf Γ (valid E p) (T+709)) (vq : Pf Γ (valid F q) (T+709))
    (ls : ∀ i, Pf Γ (named E (σ i)) (T+709)) (lt : ∀ i, Pf Γ (named F (τ i)) (T+709))
    (z : Pf Γ (computation E F U X Y V Z W e p q σ τ a') d) :
    Pf Γ (evaluated E F e p q σ τ a') (max d (max (h+30*depth a') 72+76)+120) := by
  have l := readRun paid a' sm σ g vp ls
  have r := readRun paid a' sm τ g' vq lt
  have low : 128+5*depth a' ≤ 2^240 := by omega
  refine exMap (A:=result E F U X Y V Z W e p q σ τ a')
    (B:=readings (E.map twoMore) (F.map twoMore) (twoMore e) (twoMore p) (twoMore q)
      1 0 (twoMore ∘ σ) (twoMore ∘ τ) a') (h:=max (h+30*depth a') 72+76) ?_ ?_ z ?_
  · have a := l.right
    have b := r.right
    have fe : depth (entry e.succ.succ 1 0) = 24 := rfl
    simp only [result,value,test,depth_and,depth,depth_rename,fe]; omega
  · exact (readingsDepth ..).trans (by omega)
  · intro Δ i t
    have p' := both l r low e E.carrier F.carrier i t
    simp only [tr,Line.Ground.renameTranslate] at p'
    exact p'

open Order.Compose.Joint.Ordinals (head backwardOfImages)
open GraphKit
open GraphKit.Orders (cutF edgeF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n} {R S : Fin n}
    {W₁ U₁ X₁ Y₁ Z₁ V₁ : Fin (n+2)}

/-- The only tuple hypotheses are source liveness and the actual entry
of every variable. The target guards follow by the membership clause. -/
theorem images (i : Force.extend α (head Ω) Γ)
    (sn : Pf Γ (binary NameTests.nameSet S (α 9)) projected)
    (live : ∀ j, Pf Γ (.mem (σ j) S) T)
    (links : ∀ j, Pf Γ (entry (α 5) (σ j) (τ j)) T)
    (sm : depth a' ≤ 2^220+1) (paid : 2 ≤ h)
    (g : Room (linked Γ (sourceSite α R S) (α 5))
      ((sourceSite α R S).map twoMore) U₁ X₁ Y₁ h)
    (g' : Room (linked Γ (sourceSite α R S) (α 5))
      ((targetSite α).map twoMore) V₁ Z₁ W₁ h)
    (z : Pf (linked Γ (sourceSite α R S) (α 5))
      (computation ((sourceSite α R S).map twoMore) ((targetSite α).map twoMore)
        U₁ X₁ Y₁ V₁ Z₁ W₁ (twoMore (α 5)) 1 0 (twoMore ∘ σ) (twoMore ∘ τ) a') d) :
    Pf (linked Γ (sourceSite α R S) (α 5))
      (atImages (sourceSite α R S) (targetSite α) (α 5) σ τ a')
      (max d (max (h+30*depth a') 72+76)+120) := by
  let Ξ := linked Γ (sourceSite α R S) (α 5)
  have l : Force.extend twoMore Γ Ξ := by
    intro v hv
    rw [twoMore,← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hv)))
  have k := Force.comp i l
  have dy : Pf Ξ (entry (twoMore (α 5)) 1 0) (T+635) := get List.mem_cons_self
  have vd : Pf Ξ (.mem 1 (twoMore (α 3))) (T+635) := get (.tail _ List.mem_cons_self)
  have vy := ((registryAt _).map k).member dy (carrierImage k) vd
  exact evaluatedFrom (E:=(sourceSite α R S).map twoMore) (F:=(targetSite α).map twoMore)
    (e:=twoMore (α 5)) (p:=1) (q:=0) (σ:=twoMore ∘ σ) (τ:=twoMore ∘ τ)
    sm paid g g' (Force.pad vd (by decide)) vy (fun j => Force.pad (carry l (live j)) (by decide))
    (fun j => carry l (namedAt i sn (links j) (live j))) z

/-- Both evaluations take place in the linked scope, before the negative
forcing premise is tried at any particular refinement. -/
theorem backwardOfRooms {c x : Fin n} {j : Nat} (i : Force.extend α (head Ω) Γ)
    (sn : Pf Γ (binary NameTests.nameSet S (α 9)) projected)
    (live : ∀ j, Pf Γ (.mem (σ j) S) T)
    (links : ∀ j, Pf Γ (entry (α 5) (σ j) (τ j)) T)
    (sm : depth a' ≤ 2^220) (paid : 2 ≤ h)
    (g : Room (linked Γ (sourceSite α R S) (α 5))
      ((sourceSite α R S).map twoMore) U₁ X₁ Y₁ h)
    (g' : Room (linked Γ (sourceSite α R S) (α 5))
      ((targetSite α).map twoMore) V₁ Z₁ W₁ h)
    (z : Pf (linked Γ (sourceSite α R S) (α 5))
      (computation ((sourceSite α R S).map twoMore) ((targetSite α).map twoMore)
        U₁ X₁ Y₁ V₁ Z₁ W₁ (twoMore (α 5)) 1 0 (twoMore ∘ σ) (twoMore ∘ τ) (Force.N a')) d)
    (col : Atoms.Equation.Instances Ω)
    (desc : Pf Γ (Order.describes edgeF R (α 9)) (T+48))
    (vq : Pf Γ (valid (targetSite α) x) T)
    (qp : Pf Γ (edge (targetSite α) x (α 13)) T)
    (cut : Pf Γ (cutF x (α 9) c) 24)
    (width : T+635 ≤ k)
    (space : max d (max (h+30*depth (Force.N a')) 72+76)+120 ≤ k)
    (cost : max (2^245+218) (k+185) + 7 ≤ j)
    (yes : Pf Γ (tr (targetSite α) x τ a') j) :
    Pf Γ (tr (sourceSite α R S) c σ a') (j+128) := by
  have o := images (R:=R) (a':=Force.N a') i sn live links
    (by simp only [depth]; omega) paid g g' z
  exact backwardOfImages (S:=S) (σ:=σ) (τ:=τ) (a:=a') i col desc vq qp cut
    (Force.pad o space) sm width cost yes

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
