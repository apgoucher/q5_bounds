import Q5Bounds.Q5.Lower.Frontend.ForcingMeasureResidual
import Q5Bounds.Q5.Lower.Frontend.CodeJointFreeze

/-! # Selecting the domain and the measure from bounding levels

Separation at a level L returns a name X with the extra conjunct A ∈ L
in its membership test. If L covers the subsets of the indicated set,
that conjunct follows from the other tests. The same derivation works
for both the order-type filter and the seed filter. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_rename)
open Force (Pf T Site tr Bundle)
open Search.Reflection.Operation.Forward.Joint
open SetArithmetic (rename two)
open CodeInduction
open Superhuge (both subset)
open Two (orderType domain)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

def covers : HF.Formula 2 := .all (.imp (subset 0 2) (.mem 0 1))

def filterOn (Q : HF.Formula 5) : HF.Formula 5 := andF (subset 0 1) Q

private def over : HF.Formula 6 := rename (two 1 2) covers

private def inputs (Q : HF.Formula 5) : List (HF.Formula 6) :=
  [.all (Select.iffAt (filterOn Q)), over]

private def exactLaw (Q : HF.Formula 5) : HF.Formula 6 :=
  .all (both (.mem 0 1) (rename RawSeparate.indices (filterOn Q)))

private theorem smallFilter {Q : HF.Formula 5} (d : depth Q ≤ 180) :
    depth (filterOn Q) ≤ 210 := by
  simp only [filterOn, depth_and, subset, depth]
  omega

private theorem deduct {Q : HF.Formula 5} (d : depth Q ≤ 180) :
    Pr (inputs Q) (exactLaw Q) 120 := by
  let P := rename RawSeparate.indices (filterOn Q)
  let Γ := (inputs Q).map (rename Fin.succ)
  have s : depth P ≤ 210 := by unfold P; rw [depth_rename]; exact smallFilter d
  have z : price (both (.mem 0 1) (andF (.mem 0 2) P)) ≤ R := by
    apply cost; simp only [both,depth_and,depth]; omega
  have s' : price (andF (.mem 0 2) P) ≤ R := by
    apply cost; simp only [depth_and,depth]; omega
  have a : Pr (inputs Q) (.all (Select.iffAt (filterOn Q))) 0 := take List.mem_cons_self
  have b : Pr (inputs Q) (.all (.imp (subset 0 3) (.mem 0 2))) 0 :=
    take (.tail _ List.mem_cons_self)
  have t : Pr Γ (both (.mem 0 1) (andF (.mem 0 2) P)) 2 :=
    a.fresh.enlarge (max_le le_rfl (cost (by
      change depth (.all (both (.mem 0 1) (andF (.mem 0 2) P))) ≤ 1024
      simp only [both,depth_and,depth]; omega))) le_rfl
  have u : Pr Γ (.imp (subset 0 3) (.mem 0 2)) 2 :=
    b.fresh.enlarge (max_le le_rfl (cost (by decide))) le_rfl
  have l : Pr Γ (.imp (.mem 0 1) P) 53 := by
    have m : Pr (.mem 0 1 :: Γ) (.mem 0 1) 0 := take List.mem_cons_self
    have h := ap ((t.left z).weaken (fun _ i => .tail _ i)) m
    exact (h.right s').impI.enlarge (by simp only [price,depth,R]; omega) le_rfl
  have r : Pr Γ (.imp P (.mem 0 1)) 52 := by
    have h : Pr (P :: Γ) P 0 := take List.mem_cons_self
    have sub : Pr (P :: Γ) (subset 0 3) 24 := by
      have h' : Pr (P :: Γ) (andF (subset 0 3) (rename RawSeparate.indices Q)) 0 := by
        unfold P filterOn at h
        rw [Line.rename_and] at h
        exact h
      exact h'.left (by
        apply cost; rw [depth_and,depth_rename]
        simp only [subset,depth]; omega)
    have mem := ap (u.weaken (fun _ i => .tail _ i)) sub
    have c := ap ((t.right z).weaken (fun _ i => .tail _ i)) (mem.andI h s')
    exact c.impI.enlarge (by simp only [price,depth,R]; omega) le_rfl
  have bothLaw := l.andI r (cost (by simp only [depth_and,depth]; omega))
  exact bothLaw.allI.enlarge (by simp only [price,depth,depth_and,R]; omega) (by decide)

variable {n h : Nat} {Γ : List (HF.Formula n)} {w : Site n}
    {p x : Fin n} {τ : Fin 5 → Fin n} {ρ : Fin 7 → Fin n}

attribute [local irreducible] Force.tr

private theorem removeLevel {Q : HF.Formula 5} (d : depth Q ≤ 180)
    (laws : Force.Laws Γ w) (live : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (Fin.cases x τ i)) T)
    (a : Pf Γ (Select.frozen w x τ (filterOn Q)) 0)
    (b : Pf Γ (tr w p (two (τ 0) (τ 1)) covers) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p (Fin.cases x τ) (exactLaw Q)) (h+2400) := by
  have sm := (smallFilter d).trans (show 210 ≤ 900 by decide)
  have t := Select.frozenAt sm a (Force.sameContext Γ) live
  have e : Bundle.Ready Γ w p (Fin.cases x τ) (inputs Q) h := by
    refine ⟨⟨fun u i => ?_⟩,live,names⟩
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at i
    rcases i with rfl | rfl
    · exact Force.pad t (le_trans (by decide) enough)
    rw [over,Force.trRename]
    have eq : Fin.cases x τ ∘ two 1 2 = two (τ 0) (τ 1) :=
      SetArithmetic.two_map ..
    rw [eq]
    exact b
  apply e.force (deduct d) le_rfl _ laws enough
  intro u i
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at i
  rcases i with rfl | rfl
  · have c := Select.smallIff sm
    rw [depth]
    omega
  decide

def domainQ : HF.Formula 5 := orderType 0 2
def seedQ : HF.Formula 5 := hit 2 3 0

theorem domainSmall : depth domainQ ≤ 180 := by decide +kernel
theorem seedSmall : depth seedQ ≤ 180 := (hitDepth ..).trans (by decide)

def args (L a b c : Fin n) : Fin 5 → Fin n :=
  Fin.cases L (Fin.cases a (Fin.cases b (Fin.cases c (fun _ => L))))

def domainArgs (L : Fin n) (ρ : Fin 7 → Fin n) := args L (ρ 2) (ρ 1) L
def seedArgs (L : Fin n) (ρ : Fin 7 → Fin n) := args L (ρ 4) (ρ 5) (ρ 6)

open SetArithmetic (three three_map)

private def four (a b c d : Fin n) : Fin 4 → Fin n := Fin.cases a (three b c d)

private theorem fourMap {m} (f : Fin n → Fin m) (a b c d : Fin n) :
    f ∘ four a b c d = four (f a) (f b) (f c) (f d) := by
  unfold four
  rw [← three_map]
  exact funext (Fin.cases rfl fun _ => rfl)

private theorem exactDomain :
    exactLaw domainQ = rename (three 0 3 2) (domain 0 1 2) := by rfl

private theorem exactSeed :
    exactLaw seedQ = rename (four 0 2 3 4) (defines 0 1 2 3) := by
  simp only [exactLaw,both,defines,filterOn,seedQ,Line.rename_and,rename,mapSub,mapHit]
  rfl

theorem domainAt {L : Fin n}
    (laws : Force.Laws Γ w) (live : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (level : Pf Γ (Force.named w L) T)
    (a : Pf Γ (Select.frozen w (ρ 4) (domainArgs L ρ) (filterOn domainQ)) 0)
    (b : Pf Γ (tr w p (two L (ρ 2)) covers) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p ρ (domain 4 1 2)) (h+2400) := by
  have slots : ∀ i, Pf Γ (Force.named w (Fin.cases (ρ 4) (domainArgs L ρ) i)) T :=
    Fin.cases (names 4) (Fin.cases level (Fin.cases (names 2) (Fin.cases (names 1)
      (Fin.cases level (fun _ => level)))))
  have c := removeLevel domainSmall laws live slots a b enough
  rw [exactDomain,Force.trRename,three_map] at c
  rw [show domain (4 : Fin 7) 1 2 = rename (three 4 1 2) (domain 0 1 2) from rfl,
      Force.trRename,three_map]
  exact c

theorem measureAt {L : Fin n}
    (laws : Force.Laws Γ w) (live : Pf Γ (Force.valid w p) T)
    (names : ∀ i, Pf Γ (Force.named w (ρ i)) T)
    (level : Pf Γ (Force.named w L) T)
    (a : Pf Γ (Select.frozen w (ρ 3) (seedArgs L ρ) (filterOn seedQ)) 0)
    (b : Pf Γ (tr w p (two L (ρ 4)) covers) h)
    (enough : 2*T ≤ h) :
    Pf Γ (tr w p ρ (defines 3 4 5 6)) (h+2400) := by
  have slots : ∀ i, Pf Γ (Force.named w (Fin.cases (ρ 3) (seedArgs L ρ) i)) T :=
    Fin.cases (names 3) (Fin.cases level (Fin.cases (names 4) (Fin.cases (names 5)
      (Fin.cases (names 6) (fun _ => level)))))
  have c := removeLevel seedSmall laws live slots a b enough
  rw [exactSeed,Force.trRename,fourMap] at c
  have e : defines (3 : Fin 7) 4 5 6 = rename (four 3 4 5 6) (defines 0 1 2 3) := by
    simp only [defines,both,Line.rename_and,rename,mapSub,mapHit]
    rfl
  rw [e,Force.trRename,fourMap]
  exact c

end Q5Bounds.Frontend.SetProof.Measure.Seed.Support.Pick
end
