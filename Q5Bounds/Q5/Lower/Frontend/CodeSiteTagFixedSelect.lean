import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagFixedOpen
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBranch
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicCompare

/-! # The closed-axiom selector

Use the eight literal comparisons in the actual selector, discharging
the empty final alternative by impossibility of less than zero. Every
selected pattern is read at the address of the line's conclusion. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open MatrixEval (P)
open MatrixEval.RejectPath
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get extra ap carry)
open Probe.Logic (stage Read)
open Row.MP (sat)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.matchesCode
  Q5Bounds.Q5.Lower.MatrixEval.RejectPath.TheoryCode.anyCore
  from Q5Bounds.Q5.Lower.TheoryReject
open MatrixEval.RejectPath.TheoryCode (matchesCode anyCore)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d e : Nat} {Γ : List (HF.Formula n)} {G : HF.Formula 1}
  {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)} {p q : P}

def Available (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}, Supplied Γ G s Λ →
    Pf Γ (rename (fun _ => s 2) rankF) 512

/-- A closed-code truth lemma at a live assignment. -/
def Interpretation (G : HF.Formula 1) (Λ : List (HF.Formula 0)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {a σ : Fin n},
    Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 → Pf Γ (number a) 0 →
    ∀ p : HF.Formula 0, safe p → depth (closedAt p) ≤ 1024 →
    Pf Γ (rename (fun _ => s 2) (closedAt p)) 1000 →
    Read Γ a a a a (pattern p) a → Pf Γ (sat (s 2) (s 3) a σ) (2^237)

private theorem member {u : HF.Formula 1} (ps : List (HF.Formula 1)) (i : u ∈ ps)
    (small : depth (ps.foldr andF collectionF) ≤ 1024)
    (ρ : Fin 1 → Fin n) (h : Pf Γ (rename ρ (ps.foldr andF collectionF)) d) :
    depth u ≤ 1024 ∧ Pf Γ (rename ρ u) (d+24*ps.length) := by
  induction ps generalizing d with
  | nil => cases i
  | cons p ps ih =>
    have k : price (rename ρ ((p :: ps).foldr andF collectionF)) ≤ Strong.K := by
      rw [price,depth_rename,Strong.K]
      omega
    rw [List.foldr_cons,Line.rename_and] at h k
    rw [List.foldr_cons,depth_and] at small
    rw [List.length_cons]
    rcases List.mem_cons.mp i with rfl|i
    · exact ⟨by omega,pad (h.left k) (by omega)⟩
    obtain ⟨dep,r⟩ := ih i (by omega) (h.right k)
    exact ⟨dep,pad r (by omega)⟩

private def RulesOut (G : HF.Formula 1) (Λ : List (HF.Formula 0)) (p : P) (d : Nat) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n} {f : Fin 17 → Fin n}
    {σ L Z l D M c : Fin n}, Supplied Γ G s Λ → Pf Γ (.mem σ (s 2)) 0 →
    Pf Γ (number (f 10)) 0 → Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0 →
    Pf Γ (stage.view (Probe.Logic.slots f L Z l D M c) p) 0 →
    depth (stage.view (Probe.Logic.slots f L Z l D M c) p) ≤ 2^245 → Pf Γ .bot d

private theorem split (x : RulesOut G Λ p d) (y : RulesOut G Λ q e) :
    RulesOut G Λ (.either p q) (max d e + 10) := by
  intro n Γ s f σ L Z l D M c A live num no t z
  let r := Probe.Logic.slots f L Z l D M c
  let a := stage.view r p
  let b := stage.view r q
  change Pf Γ (orF a b) 0 at t
  change depth (orF a b) ≤ _ at z
  rw [DecoderLookup.orDepth] at z
  have branch {u : P} {j : Nat} (h : RulesOut G Λ u j) (depthU : depth (stage.view r u) ≤ 2^245) :
      Pf Γ ((stage.view r u).imp .bot) (j+2) := by
    let w := stage.view r u
    have now := h (f:=f) (σ:=σ) (s:=s) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
      (A.map (Force.addContext Γ w)) (extra w live) (extra w num) (extra w no)
      (get List.mem_cons_self) depthU
    apply now.impI.enlarge _ le_rfl
    simp only [price,depth,Strong.K,w]
    omega
  exact pad (ap (branch y (by change depth b ≤ _; omega))
    (ap t (branch x (by change depth a ≤ _; omega)))) (by omega)

private abbrev scanCost := 2^237 + 1000 + 2^226*127000 + 2^230

private theorem selected (k : Available G Λ) (work : Interpretation G Λ)
    (p : HF.Formula 0) (small : safe p) (i : closedAt p ∈ fixedLaws) :
    RulesOut G Λ (matchesCode (WholenessProof.pureSentence p)) scanCost := by
  intro n Γ s f σ L Z l D M c A live num no t size
  refine openFixed (f:=f) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
    (d:=2^237+1000) p small A.basis num t size ?_
  intro m Δ g h r
  obtain ⟨low,truth⟩ := member fixedLaws i rankDepth _ (k (A.map h))
  have result := work (A.map h) (carry h live) (Row.MP.numMap h num) p small low
    (pad truth (by decide)) r
  have neg := carry h no
  rw [rename,Row.MP.satMap,rename] at neg
  exact pad (ap neg result) (by decide)

private theorem coreList (k : Available G Λ) (work : Interpretation G Λ)
    (xs : List PureZFCore.Axiom) (incl : ∀ x ∈ xs, x ∈ core) :
    RulesOut G Λ (anyCore xs) (scanCost + 10*xs.length) := by
  induction xs with
  | nil =>
    intro n Γ s f σ L Z l D M c A _ _ _ t sm
    exact pad (Probe.Logic.emptyCase (s:=stage) (f:=Probe.Logic.slots f L Z l D M c)
      A.basis t sm) (by decide)
  | cons a xs ih =>
    have i := incl a List.mem_cons_self
    have mem : closedAt (PureZFCore.sentence a) ∈ fixedLaws :=
      .tail _ (.tail _ (List.mem_map_of_mem (f:=fun a => closedAt (PureZFCore.sentence a)) i))
    have v : RulesOut G Λ _ _ := split (selected k work _ (coreSafe a) mem)
      (ih (fun x j => incl x (.tail _ j)))
    rw [anyCore,List.length_cons]
    intro n Γ s f σ L Z l D M c A live num no t small
    exact pad (v (s:=s) (f:=f) (σ:=σ) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c)
      A live num no t small) (by omega)

theorem fixedRead (k : Available G Λ) (work : Interpretation G Λ) : FixedRead G Λ := by
  have choice : RulesOut G Λ _ _ := selected k work _ choiceSafe (.tail _ List.mem_cons_self)
  have huge : RulesOut G Λ _ _ := selected k work _ hugeSafe List.mem_cons_self
  have h : RulesOut G Λ _ _ := split (coreList k work core (fun _ i => i)) (split choice huge)
  intro n Γ s f σ L Z l D M c A live _ parts t sz
  let N := (sat (s 2) (s 3) (f 10) σ).imp .bot
  let w := number (f 10)
  have e := Force.comp (Force.addContext Γ N) (Force.addContext (N :: Γ) w)
  have b := h (s:=s) (f:=f) (σ:=σ) (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M) (c:=c) (A.map e)
    (extra w (extra N live)) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
    (extra w (extra N t)) sz
  have u : Pf Γ w 48 := parts.right.enlarge (by decide) le_rfl
  apply (b.inlineProof (extra N u)).impI.classical.enlarge _ (by decide)
  simp only [N,price,depth,Strong.K,Row.MP.satDepth]
  decide

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
