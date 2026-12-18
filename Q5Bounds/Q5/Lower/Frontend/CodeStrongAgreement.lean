import Q5Bounds.Q5.Lower.Frontend.CodeStrongInduction
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderLookupFilter

/-! # Applying strong induction under the actual decoder assumptions

Obtain both number guards from the region and the prefix instance
from the prepaid list. No additional Separation formula is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Strong
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_rename)
open private Line.omegaF from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private Line.rename_ex Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m} {θ : Fin 1 → Fin n}
    {y U : Fin n} {P : HF.Formula 5} {σ : Fin 4 → Fin n}

private theorem narrow (q : HF.Formula n) (i : Pf Γ (andF p q) d)
    (b : depth (andF p q) ≤ 800) : Pf Γ q (d+24) ∧ depth q ≤ 800 := by
  refine ⟨i.right (fit (by omega)), ?_⟩
  rw [GraphKit.depth_and] at b
  omega

private theorem omegaPart (r : Pf Γ (rename (fun _ => U) Line.regionF) e) :
    Pf Γ (rename (fun _ => U) Line.omegaF) (e+72) := by
  have b : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at r b
  obtain ⟨q,u⟩ := narrow _ r b
  obtain ⟨z,v⟩ := narrow _ q u
  exact (narrow _ z v).1

def omegaBody (X V : Fin n) :=
  andF (.mem X V) (andF (AddAdvance.induct X) (numbers X))

private theorem usePair {v i g : HF.Formula (n+1)}
    (smh : depth (andF v (andF i g)) ≤ 120) (sm : depth p ≤ 1000)
    (t : Pf (g :: i :: andF v (andF i g) :: Γ.map (rename Fin.succ)) (rename Fin.succ p) d) :
    Pf (andF v (andF i g) :: Γ.map (rename Fin.succ)) (rename Fin.succ p) (max d 48+6) := by
  let h := andF v (andF i g)
  let Θ := h :: Γ.map (rename Fin.succ)
  have q : Pf Θ h 0 := get List.mem_cons_self
  have both : Pf Θ (andF i g) 24 := q.right (fit (by omega))
  have gh : price (andF i g) ≤ K := fit (by rw [GraphKit.depth_and] at smh; omega)
  have a := both.left gh
  have b := both.right gh
  apply (a.cut ((extra i b).cut t)).enlarge
  · simp only [GraphKit.depth_and] at smh
    simp only [price,depth,depth_rename,K]
    omega
  · omega

/-- Extract the actual omega witness and cut its two facts into the
induction as height-zero hypotheses. -/
theorem withDomain (r : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (sm : depth p ≤ 1000)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ {X : Fin m}, Domain Δ X → Pf Δ (rename f p) d) :
    Pf Γ p (max d e + 200) := by
  let h := omegaBody (0 : Fin (n+1)) U.succ
  have w : Pf Γ (ex h) (e+72) := by
    have w := omegaPart r
    rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at w
    exact w
  have smh : depth h ≤ 120 := of_decide_eq_true rfl
  have f := usePair (Γ:=Γ) (p:=p) (d:=d) (v:=.mem 0 U.succ) (i:=AddAdvance.induct 0) (g:=numbers 0) smh sm
    (body (fun _ k => .tail _ (.tail _ (bind Γ h _ k))) (X:=0)
      ⟨get (.tail _ List.mem_cons_self),get List.mem_cons_self⟩)
  exact pad (w.exE (q:=p) f (room (by rw [GraphKit.depth_ex]; omega)) (room (by omega))) (by omega)

/-- Read a paid test in the current slots. The extension from a single
parameter is the actual one used to place the decoder input list. -/
theorem paid (a : Force.extend θ DecoderLookup.inputs Γ)
    (i : P ∈ DecoderLookup.tests) : Order.closed n (RawSeparate.sepF P) ∈ Γ := by
  have m : RawSeparate.sepF P ∈ DecoderLookup.laws := List.mem_map_of_mem i
  have h := a (closedAtInput (RawSeparate.sepF P)) (List.mem_map_of_mem m)
  rw [closedAtInput,Line.rename_comp,show θ ∘ Fin.elim0 = Fin.elim0 from
    funext fun j => j.elim0] at h
  exact h

theorem Progressive.fromRegion (a : Progressive Γ P σ d) (env : Order.EqEnv Γ)
    (r : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ)
    (i : before P ∈ DecoderLookup.tests) (t : Pf Γ (number y) 512) :
    Pf Γ (test P σ y) (max (d+16384) e + 200) := by
  have h : depth (before P) ≤ 1000 := (DecoderLookup.small i).trans (by decide)
  apply withDomain r (by rw [test,depth_rename]; rw [beforeDepth] at h; omega)
  intro m Δ f ext X w
  have a' : Progressive Δ P (f ∘ σ) d := fun j => a (Force.comp ext j)
  rw [renameTest]
  exact a'.induct (env.map ext) w h (paid (Force.comp inputs ext) i) (carry ext t)

/-- The two graphs and their common cut. The last slot is unused. -/
def agrees : HF.Formula 5 :=
  .imp (.mem 0 3) (.all (DecoderLookup.iffF (entry 2 1 0) (entry 3 1 0)))

theorem agreementShape : before agrees = DecoderLookup.agreementTest := rfl

theorem agreementAt (σ : Fin 4 → Fin n) (y : Fin n) :
    test agrees σ y = .imp (.mem y (σ 2))
      (.all (DecoderLookup.iffF (entry (σ 0).succ y.succ 0) (entry (σ 1).succ y.succ 0))) := rfl

theorem agreementPaid : before agrees ∈ DecoderLookup.tests := by
  rw [agreementShape]
  exact List.mem_append_right _ (.tail _ List.mem_cons_self)

/-- The agreement induction required when comparing two retained
history graphs. Only the local comparison premise remains. -/
theorem agreement (a : Progressive Γ agrees σ d) (env : Order.EqEnv Γ)
    (r : Pf Γ (rename (fun _ => U) Line.regionF) e)
    (inputs : Force.extend θ DecoderLookup.inputs Γ) (t : Pf Γ (number y) 512) :
    Pf Γ (.imp (.mem y (σ 2))
      (.all (DecoderLookup.iffF (entry (σ 0).succ y.succ 0) (entry (σ 1).succ y.succ 0))))
      (max (d+16384) e + 200) :=
  a.fromRegion env r inputs agreementPaid t

end Q5Bounds.Frontend.SetProof.Strong
end
