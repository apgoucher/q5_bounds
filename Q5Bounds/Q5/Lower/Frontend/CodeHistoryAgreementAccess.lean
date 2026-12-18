import Q5Bounds.Q5.Lower.Frontend.CodeHistoryAgreementCompute

/-! # Using the actual separated graph at a guarded child -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open Strong
open GuardRewrite (Bi lift)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open DecoderLookup (iffF iffDepth numberDepth entryDepth histF stepF matchesF child onlyF readF)
open Source.Forcing (Decoder)
open Source.Forcing.Arithmetic.Test (decoder)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q t : HF.Formula n}
    {Δ : List (HF.Formula m)} {ρ : Fin n → Fin m} {σ : Fin 4 → Fin n} {P : HF.Formula 6}
    {g f a b c x y i j U L s D : Fin n}

/-- Both readings retain the number guard and the graph law under every binder. -/
structure Access (Γ : List (HF.Formula n)) (P : HF.Formula 6) (σ : Fin 4 → Fin n)
    (g i : Fin n) : Prop where
  base : Ground Γ (σ 0)
  lawAt : Pf Γ (law (select P) (σ 0) g σ) 0
  num : Pf Γ (number i) 512

theorem Access.map (a : Access Γ P σ g i) (e : Force.extend ρ Γ Δ) :
    Access Δ P (ρ ∘ σ) (ρ g) (ρ i) := by
  have t := carry e a.lawAt
  have j := carry e a.num
  rw [renameLaw] at t
  rw [Line.rename_number] at j
  exact ⟨a.base.map e,t,j⟩

theorem Access.fresh (a : Access Γ P σ g i) :
    Access (lift Γ) P (Fin.succ ∘ σ) g.succ i.succ :=
  a.map (ρ:=Fin.succ) fun _ h => List.mem_map_of_mem h

theorem Access.next (a : Access Γ P σ g i) (p : HF.Formula (n+1)) :
    Access (p :: lift Γ) P (Fin.succ ∘ σ) g.succ i.succ :=
  a.map (Strong.bind Γ p)

theorem Access.push (a : Access Γ P σ g i) (p : HF.Formula n) :
    Access (p :: Γ) P σ g i := a.map (Force.addContext Γ p)

theorem Ground.childNumber (a : Ground Γ U) (ni : Pf Γ (number i) 512)
    (k : Pf Γ (.mem b i) 512) :
    Pf Γ (number b) 9120 := by
  obtain ⟨_,h⟩ := a.site.testInputs
  exact lower (goodCut a.site.eq a.site.region h ni) k

theorem Access.child (a : Access Γ P σ g i) (sm : depth P ≤ 500) (guard : Guard P)
    (k : Pf Γ (.mem b i) 512) (y : Fin n) :
    Bi Γ (entry g b y) (result P σ b y) K 12288 := by
  have nb := a.base.childNumber a.num k
  have u := a.push (number b)
  have t := u.base.entryIff (σ:=σ) (g:=g) sm guard u.lawAt (i:=b) (get List.mem_cons_self) y
  have c : depth (result P σ b y) ≤ 500 := by rw [result,depth_rename]; exact sm
  have j : Pf Γ (iffF (entry g b y) (result P σ b y)) 9121 := by
    apply (nb.cut t).enlarge _ le_rfl
    simp only [price,depth,iffDepth,entryDepth,numberDepth,K]
    omega
  have w : price (iffF (entry g b y) (result P σ b y)) ≤ K :=
    fit (by rw [iffDepth,entryDepth]; omega)
  exact Bi.ofProofs (pad (j.left w) (by decide)) (pad (j.right w) (by decide))

theorem Access.term (a : Access Γ termRead σ g i)
    (k : Pf Γ (.mem b i) 512) (y : Fin n) :
    Bi Γ (entry g b y) (readF (σ 2) (σ 0) (σ 1) b y) K 12288 := by
  have t := a.child termSize termGuard k y
  rw [termAt] at t
  exact t

theorem Access.formula (a : Access Γ formulaRead σ g i)
    (k : Pf Γ (.mem b i) 512) (y : Fin n) :
    Bi Γ (entry g b y) (Row.MP.sat (σ 0) (σ 1) b y) K 12288 := by
  have t := a.child formulaSize formulaGuard k y
  rw [formulaAt,Row.MP.satAt] at t
  exact t

end Q5Bounds.Frontend.SetProof.HistoryAgreement.Graph
end
