import Q5Bounds.Q5.Lower.Frontend.CodeSetProof

/-! # Interpreting a free proof context in the hereditary quotient -/
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open SetArithmetic (rename)
open GraphKit (depth)
open CodeInduction (top)
open CodeInduction.Line (read)
open CodeInduction.Line.Ground (old)
open Source (Deduction)
open RawAccessibleNames (guard)
variable {n m k d h : Nat} {F : Ctx} {Γ : Assumptions F}
  {Δ : List (HF.Formula n)} {p q : HF.Formula n}
open CodeInduction
open private Line.Ground.shiftRead from Q5Bounds.Q5.Lower.Frontend.CodeSearchOrder
open private Line.Gen.wkGuard from Q5Bounds.Q5.Lower.Frontend.CodeLineGen
open private Line.Ground.specialiseAt from Q5Bounds.Q5.Lower.Frontend.CodeForceMP
open private Line.Ground.readAll from Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
open private Line.read_imp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {ρ : Fin n → Raw F} {r e : Nat}

structure Supply (Γ : Assumptions F) (ρ : Fin n → Raw F)
    (Δ : List (HF.Formula n)) (k h : Nat) : Prop where
  live (i : Fin n) : Deduction Γ (guard (ρ i)) k h
  facts (u : HF.Formula n) : u ∈ Δ → Deduction Γ (read u ρ) k h

theorem Supply.assume (a : Supply Γ ρ Δ k h) (u : HF.Formula n) :
    Supply (read u ρ :: Γ) ρ (u :: Δ) k (h+1) := by
  refine ⟨fun i => (a.live i).weaken _,?_⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact (Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _)
  · exact (a.facts v hv).weaken _

theorem Supply.subst {Δ : List (HF.Formula m)} (σ : Fin m → Fin n)
    (a : Supply Γ ρ (Δ.map (rename σ)) k h) : Supply Γ (ρ ∘ σ) Δ k h := by
  refine ⟨fun i => a.live (σ i), fun u hu => ?_⟩
  rw [← Line.read_rename]
  exact a.facts _ (List.mem_map_of_mem hu)

theorem Supply.bind (a : Supply Γ ρ Δ k h) :
    Supply (guard top :: liftHyps .raw Γ) (Fin.cases top (old ∘ ρ))
      (Δ.map (rename Fin.succ)) k (h+2) := by
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Deduction.hyp .here).enlarge (Nat.zero_le _) (Nat.zero_le _)
    · have t := (a.live j).lift Kind.raw
      rw [Line.Gen.wkGuard] at t
      exact t.weaken _
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    rw [Line.read_rename]
    have t := (a.facts v hv).lift Kind.raw
    rw [Line.Ground.shiftRead] at t
    exact t.weaken _

private theorem classicalStep {a : Form F}
    (room : formulaRank a + 6 ≤ k)
    (p : Deduction Γ ((a.imp .falsum).imp .falsum) k d) :
    Deduction Γ a k (d+8) := by
  obtain ⟨t,r,l⟩ := p
  let z : Proof (a.neg :: Γ) (a.imp .falsum) :=
    .intro (.contradiction (.hyp .here) (.hyp (.there .here)))
  refine ⟨.byContradiction ((t.weaken _).mp z),?_,?_⟩
  · simp only [z,Proof.byContradiction,Proof.falseE,Proof.rank,Proof.rank_contradiction,formulaRank]
    omega
  · simp only [z,Proof.byContradiction,Proof.falseE,Proof.height,Proof.height_contradiction]
    omega

theorem readPrice (p : HF.Formula n) (ρ : Fin n → Raw F) :
    formulaRank (read p ρ) + 6 ≤ price p :=
  (Nat.add_le_add_right (Line.read_rank p ρ) 6).trans (by unfold price; omega)

/-- Compile a checked set proof under *any* assignment of hereditary
representatives, paying for the supplied facts just once on a branch. -/
theorem Deriv.transport (a : Deriv Δ p r d) (room : r ≤ k)
    (s : Supply Γ ρ Δ k h) :
    Deduction Γ (read p ρ) k (h+d) := by
  induction a generalizing F Γ h with
  | hyp i => exact s.facts _ i
  | @impI n Δ u v r e a ih =>
    have b := (ih ((max_le_iff.mp room).1) (s.assume u)).intro
    have w := (readPrice (.imp u v) ρ).trans ((max_le_iff.mp room).2)
    rw [Line.read_imp] at w ⊢
    exact b.enlarge (by omega) (by omega)
  | mp f x ih jh =>
    have b := ih ((max_le_iff.mp room).1) s
    rw [Line.read_imp] at b
    exact (b.mp (jh ((max_le_iff.mp room).2) s)).enlarge (by omega) (by omega)
  | classical a ih =>
    have b := ih ((max_le_iff.mp room).1) s
    rw [Line.read_imp,Line.read_imp] at b
    exact (classicalStep ((readPrice _ ρ).trans ((max_le_iff.mp room).2)) b).enlarge
      le_rfl (by omega)
  | @allI n Δ p r e a ih =>
    have b := (ih ((max_le_iff.mp room).1) s.bind).intro.allI
    have w := (readPrice (.all p) ρ).trans ((max_le_iff.mp room).2)
    rw [Line.Ground.readAll] at w ⊢
    rw [Proof.formulaRank_all] at w
    exact b.enlarge (by omega) (by omega)
  | @allE n Δ p r e a i ih =>
    have w := (readPrice (.all p) ρ).trans ((max_le_iff.mp room).2)
    have l := (s.live i).enlarge le_rfl (Nat.le_add_right h e)
    have b := Line.Ground.specialiseAt p ρ (ρ i) (ih ((max_le_iff.mp room).1) s) l
    rw [Line.read_rename,show ρ ∘ atSlot i = Fin.cases (ρ i) ρ from
      funext (Fin.cases rfl fun _ => rfl)]
    exact b.enlarge (by omega) (by omega)
  | subst a σ ih =>
    rw [Line.read_rename]
    exact ih room (Supply.subst σ s)
  | weaken a incl ih =>
    exact ih room ⟨s.live, fun u hu => s.facts _ (incl _ hu)⟩
  | enlarge a rk ht ih =>
    exact (ih (rk.trans room) s).enlarge le_rfl (Nat.add_le_add_left ht h)

end Q5Bounds.Frontend.SetProof
