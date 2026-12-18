import Q5Bounds.Q5.Lower.ScopedFinite

namespace Q5Bounds.Q5.Lower.ScopedFinite.OuterScheme
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder CutoffCompactness ScopeCalculus
open MoveLive

variable {F : Ctx} {K : Book F} {Γ : Assumptions F} {c : Raw F}

private abbrev top (F : Ctx) : Raw (.raw::F) := .fvar .here

def one (c : Raw F) (B : BinaryDesc F) : Form F :=
  (collectSequent (c.weakenFree Kind.raw) (B.weakenFree Kind.raw)
    (top F)).forallFreeTop Kind.raw

def collections (c : Raw F) : List (BinaryDesc F) → Form F
  | [] => .truth
  | B :: rs => (one c B).conj (collections c rs)

def packet (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) : Form (.raw::F) :=
  (below (a.weakenFree Kind.raw) (top F)).conj ((law D).conj
    ((restriction (top F) (subsetDescriptor (.raw::F))).conj
      (collections (top F) (rs.map fun b => b.weakenFree Kind.raw))))

def scheme (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) : Form F :=
  (packet a D rs).existsFreeTop Kind.raw

private def collectAll (active : Record.outer c ∈ K)
    {B : BinaryDesc F} (reg : Record.registered c B ∈ K) : Proof K Γ (one c B) :=
  .allI (.collect (c := c.weakenFree Kind.raw) (B := B.weakenFree Kind.raw)
    (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) active)
    (List.mem_map_of_mem (f := Record.rename (VariableRenaming.weaken Kind.raw)) reg)
    (top F))

private def collectList (active : Record.outer c ∈ K) (rs : List (BinaryDesc F))
    (regs : ∀ B ∈ rs, Record.registered c B ∈ K) : Proof K Γ (collections c rs) :=
  match rs with
  | [] => .kernel (.logical_axiom .truth_intro)
  | b :: bs =>
    .andI (collectAll active (regs b (.head _)))
      (collectList active bs (fun b h => regs b (.tail _ h)))

private def assertion (p : Form (.raw::F)) : Form F := p.existsFreeTop Kind.raw

private def newestIntro (p : Form (.raw::F)) :
    HilbertBaseAxiom language (.imp p ((assertion p).weakenFree Kind.raw)) := by
  simpa [assertion, Formula.existsFreeTop] using
    (@HilbertBaseAxiom.exists_introduction language (.raw::F) Kind.raw
      (p.abstractFreeTop.weakenFree Kind.raw) (@FirstOrder.Term.newestFree language [] F Kind.raw))

private def close {K : Book (.raw::F)} {Γ : Assumptions (.raw::F)}
    {p : Form (.raw::F)} (proof : Proof K Γ p) :
    Proof K Γ ((assertion p).weakenFree Kind.raw) :=
  .impE (.kernel (.logical_axiom (newestIntro p))) proof

private def records (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    Book (.raw::F) := .outer (top F) :: declare K a D rs

private def hypotheses (D : Desc F) (Γ : Assumptions F) : Assumptions (.raw::F) :=
  law D :: restriction (top F) (subsetDescriptor (.raw::F)) :: liftHyps .raw Γ

private theorem registered (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    ∀ B ∈ rs.map (fun b => b.weakenFree Kind.raw),
      Record.registered (top F) B ∈ records (K := K) a D rs := by
  intro B h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact .tail _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem
    (f := fun r => Record.registered (top F) (r.weakenFree Kind.raw)) hb))))

private def assemble (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    Proof (records (K := K) a D rs) (hypotheses D Γ) (packet a D rs) :=
  .andI (.small (.tail _ (.tail _ (.head _)))) (.andI (.hypothesis 0 rfl)
    (.andI (.hypothesis 1 rfl)
      (collectList (.head _) _ (registered (K := K) a D rs))))

/-- The outer name is closed by a single eigenvariable scope. -/
def proof (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    Proof K Γ (scheme a D rs) :=
  .nested a D rs (subsetDescriptor (.raw::F))
    (close (assemble (K := K) (Γ := Γ) a D rs))

private theorem absRank {i : Kind} (p : Form (i::F)) :
    formulaRank p.abstractFreeTop = formulaRank p :=
  formulaRank_subst p .abstractFreeTop

private theorem caseRank (c : Raw F) (B : BinaryDesc F) (u : Raw F) :
    formulaRank (collectSequent c B u) = formulaRank B + 2 := by
  have w : formulaRank (atWitness B u) = formulaRank B := formulaRank_subst B _
  simp only [collectSequent,smallWitness,someWitness,Formula.existsFreeTop,formulaRank,
    sortRank,absRank,below,w]
  omega

private theorem oneRank (c : Raw F) (B : BinaryDesc F) :
    formulaRank (one c B) = formulaRank B + 4 := by
  simp only [one,Formula.forallFreeTop,formulaRank,absRank,caseRank,rankLift]

private theorem oneCost (active : Record.outer c ∈ K)
    {B : BinaryDesc F} (reg : Record.registered c B ∈ K) :
    cost (collectAll (Γ := Γ) active reg) = 2 * formulaRank B + 10 := by
  simp only [collectAll,cost,absRank,caseRank,rankLift]
  omega

private def sum (rs : List (BinaryDesc F)) := (rs.map formulaRank).sum

private theorem listRank (rs : List (BinaryDesc F)) :
    formulaRank (collections c rs) ≤ sum rs + 4 := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    rw [collections,formulaRank,oneRank]
    simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem listCost (active : Record.outer c ∈ K) (rs : List (BinaryDesc F))
    (regs : ∀ B ∈ rs, Record.registered c B ∈ K) {R : Nat} (bound : sum rs ≤ R) :
    cost (collectList (Γ := Γ) active rs regs) ≤ rs.length * (3*R+20) + 24 := by
  induction rs with
  | nil => simp only [collectList,cost,RawKernel.cost,RawKernel.leafCost,List.length_nil,collections,formulaRank]; omega
  | cons b bs ih =>
    have h : formulaRank b + sum bs ≤ R := bound
    have rest := ih (fun t ht => regs t (.tail _ ht)) (by omega)
    have rank := listRank (c := c) (b::bs)
    rw [collections] at rank
    change _ ≤ formulaRank b + sum bs + 4 at rank
    simp only [collectList,cost,oneCost]
    rw [List.length_cons,Nat.succ_mul bs.length]
    omega

private theorem closeCost {K : Book (.raw::F)} {Γ : Assumptions (.raw::F)}
    {p : Form (.raw::F)} (h : Proof K Γ p) :
    cost (close h) ≤ cost h + 3 * formulaRank p + 36 := by
  have r : formulaRank ((assertion p).weakenFree Kind.raw) = formulaRank p := by
    simp only [rankLift,assertion,Formula.existsFreeTop,formulaRank,sortRank,absRank]
    omega
  rw [close,cost,cost,RawKernel.cost,RawKernel.leafCost,formulaRank,r]
  omega

private theorem sumLift (rs : List (BinaryDesc F)) :
    sum (rs.map fun b => b.weakenFree Kind.raw) = sum rs := by
  unfold sum
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  exact rankLift b _

def weight (D : Desc F) (rs : List (BinaryDesc F)) :=
  formulaRank D + (rs.map formulaRank).sum

/-- Linear in the descriptor ranks for a fixed number of relations. -/
def price (D : Desc F) (rs : List (BinaryDesc F)) :=
  rs.length * (3 * weight D rs + 20) + 6 * weight D rs + 180

private theorem partsRank (D : Desc F) (rs : List (BinaryDesc F)) :
    formulaRank (law D) ≤ weight D rs + 12 ∧
    formulaRank (restriction (top F) (subsetDescriptor (.raw::F))) ≤ weight D rs + 12 ∧
    formulaRank (collections (top F) (rs.map fun b => b.weakenFree Kind.raw)) ≤ weight D rs + 12 := by
  have hl := rankLaw D
  have hr := restrictionRank (top F) (subsetDescriptor (.raw::F))
  rw [subsetDescriptor_rank] at hr
  have hc := listRank (c := top F) (rs.map fun b => b.weakenFree Kind.raw)
  rw [sumLift] at hc
  unfold weight
  unfold sum at hc
  omega

theorem packetRank (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    formulaRank (packet a D rs) ≤ weight D rs + 12 := by
  have := partsRank D rs
  simp only [packet,formulaRank,below]
  omega

theorem schemeRank (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    formulaRank (scheme a D rs) ≤ weight D rs + 12 := by
  simp only [scheme,Formula.existsFreeTop,formulaRank,absRank,sortRank]
  have := packetRank a D rs
  omega

private theorem assembleCost (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    cost (assemble (K := K) (Γ := Γ) a D rs) ≤
      rs.length * (3 * weight D rs + 20) + 3 * weight D rs + 78 := by
  have available : Record.outer (top F) ∈ records (K := K) a D rs := .head _
  have enough : sum (rs.map fun b => b.weakenFree Kind.raw) ≤ weight D rs := by
    rw [sumLift]
    exact Nat.le_add_left ..
  have bulk := listCost (Γ := hypotheses D Γ) available _ (registered a D rs) enough
  rw [List.length_map] at bulk
  have := partsRank D rs
  simp only [assemble,cost,formulaRank,below]
  generalize hc : cost (collectList (Γ := hypotheses D Γ) available _ (registered a D rs)) = Z at bulk
  erw [hc]
  omega

theorem proofCost (a : Raw F) (D : Desc F) (rs : List (BinaryDesc F)) :
    cost (proof (K := K) (Γ := Γ) a D rs) ≤ price D rs := by
  have h := closeCost (assemble (K := K) (Γ := Γ) a D rs)
  have k := assembleCost (K := K) (Γ := Γ) a D rs
  have rank := packetRank a D rs
  simp only [proof,cost,nestCost,nestGrade,nestRank,subsetDescriptor_rank,price]
  unfold cutCost
  have eq : formulaRank D + (rs.map formulaRank).sum = weight D rs := rfl
  generalize hc : cost (close (assemble (K := K) (Γ := Γ) a D rs)) = Z at h
  erw [hc]
  omega

end Q5Bounds.Q5.Lower.ScopedFinite.OuterScheme
