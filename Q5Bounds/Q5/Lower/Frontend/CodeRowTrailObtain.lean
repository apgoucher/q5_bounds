import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportRequest
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailNativeOpen

/-! # Opening the request and the path before choosing the search bound

Only the local proof and its input need to be fixed before the path
parameters are known. The auxiliary search register Z can reuse w
since both report translations work at every value of that register. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
open Q5Bounds.Q5.Lower Q5Bounds.Theory
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open MatrixEval (P Arg shift)
open MatrixEval.RejectPath
open MatrixEval.Limited (assign top)
open Item1IntrinsicQuantified (N)
open Item1SchemaChallenge (sig)
open SetArithmetic (rename Slots)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_comp Line.rename_number Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Strong (Pf K get pad ap extra)
variable {n m d e : Nat} {Γ : List (HF.Formula n)}
  {B : SortContext sig} {f : Fin m → Fin n}

open SetArithmetic (three)

variable {x L Z X l D M i h k v r b₀ : Fin n} {p : P}

variable {t w : Fin n}

open MP.Witness.Reach (Base)
open Source.Forcing.Arithmetic.Test (pairF)
variable {r' b z : Fin n}

open DecoderArithmetic.Values (num carry succMap)
open MP.Witness.Reach (marked stepMap)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem chooseLimit {Q : HF.Formula n} (nz : AddSeed.Pf Γ (number z) 0)
    (A : Base Γ) (line : Probe.LineData Γ X r r' i h k v)
    (a : depth Q ≤ 2^245) (nb : AddSeed.Pf Γ (number b) 0) (req : AddSeed.Pf Γ (pairF b r X) 0)
    (nl : AddSeed.Pf Γ (number l) 0) (nM : AddSeed.Pf Γ (number M) 0)
    (nw : AddSeed.Pf Γ (number w) 0) (nD : AddSeed.Pf Γ (number D) 0)
    (s : AddSeed.Pf Γ (successor w D) 0)
    (root : Pf Γ (DecoderArithmetic.Path.point r l M w) 96)
    (path : Pf Γ (MP.Witness.Reach.step i l M w) 96)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L, Setup Δ L (g w) (g X) (g l) (g D) (g M)
        (g w) (g r) (g r') (g b) (g i) (g h) (g k) (g v) →
      AddSeed.Pf Δ (.mem (g z) L) 0 → Pf Δ (rename g Q) d) :
    Pf Γ Q (d+2^234) := by
  let xs := [X,i,h,k,v,D,l,M,r,b,z]
  have terms : ∀ t ∈ xs, AddSeed.Pf Γ (number t) 0 := by
    simp only [xs,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    exact ⟨line.input,line.node,line.head,line.label,line.payload,nD,nl,nM,line.root,nb,nz⟩
  refine above A xs nw terms (of_decide_eq_true rfl) a ?_
  intro m Δ g j L nL strict
  simp only [xs,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true] at strict
  obtain ⟨sX,si,sh,sk,sv,sD,sl,sM,sr,sb,sz⟩ := strict
  have rp := carry j req
  rw [Line.rename_pair] at rp
  have t := Strong.carry j path
  rw [stepMap] at t
  exact body j L ⟨line.map j,⟨nL,sX,si,sh,sk,sv⟩,num j nw,num j nl,num j nD,num j nw,
    num j nM,num j nb,succMap j s,sD,sl,sM,sr,sb,rp,marked j root,t⟩ sz

private theorem chooseNext {Q : HF.Formula n} (nz : AddSeed.Pf Γ (number z) 0)
    (A : Base Γ) (line : Probe.LineData Γ X r r' i h k v)
    (sm : depth Q ≤ 2^245)
    (nb : AddSeed.Pf Γ (number b) 0) (req : AddSeed.Pf Γ (pairF b r X) 0)
    (nl : AddSeed.Pf Γ (number l) 0) (nM : AddSeed.Pf Γ (number M) 0)
    (nw : AddSeed.Pf Γ (number w) 0)
    (root : Pf Γ (DecoderArithmetic.Path.point r l M w) 96)
    (path : Pf Γ (MP.Witness.Reach.step i l M w) 96)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L D,
      Setup Δ L (g w) (g X) (g l) D (g M) (g w) (g r) (g r') (g b) (g i) (g h) (g k) (g v) →
      AddSeed.Pf Δ (.mem (g z) L) 0 → Pf Δ (rename g Q) d) : Pf Γ Q (d+2^234+1000) := by
  refine nextNumber (d:=d+2^234) A nw sm ?_
  intro z Ξ u e D nD s
  have rp := carry e req
  rw [Line.rename_pair] at rp
  have t := Strong.carry e path
  rw [stepMap] at t
  have si : depth (rename u Q) ≤ 2^245 := by rwa [depth_rename]
  refine chooseLimit (d:=d) (num e nz) (A.map e) (line.map e) si
    (num e nb) rp (num e nl) (num e nM) (num e nw) nD s (marked e root) t ?_
  intro k Y f j L y sz
  rw [Line.rename_comp]
  exact body (Force.comp e j) L (f D) y sz

private theorem chooseAll {Q : HF.Formula n} (nz : AddSeed.Pf Γ (number z) 0)
    (A : Base Γ)
    (line : Probe.LineData Γ X r r' i h k v) (sm : depth Q ≤ 2^245)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M w b,
      Setup Δ L Z (g X) l D M w (g r) (g r') b (g i) (g h) (g k) (g v) →
      AddSeed.Pf Δ (.mem (g z) L) 0 → Pf Δ (rename g Q) d) : Pf Γ Q (d+2^234+1000+2^230+2^230) := by
  refine requestOpen (d:=d+2^234+1000+2^230) A line sm ?_
  intro m Δ f j b nb req
  have sm₁ : depth (rename f Q) ≤ 2^245 := by rwa [depth_rename]
  refine openPath (d:=d+2^234+1000) (A.map j) (line.map j) sm₁ ?_
  intro q Θ g o l M w nl nM nw root path
  rw [Line.rename_comp]
  have h₁ := Force.comp j o
  have sm₂ : depth (rename (g ∘ f) Q) ≤ 2^245 := by rwa [depth_rename]
  have rp := carry o req
  rw [Line.rename_pair] at rp
  refine chooseNext (d:=d) (num h₁ nz) (A.map h₁) (line.map h₁) sm₂ (num o nb) rp nl nM nw root path ?_
  intro k Y z m L D y sz
  rw [Line.rename_comp]
  exact body (Force.comp h₁ m) L (z w) (z l) D (z M) (z w) (z (g b)) y sz

/-- One limit suffices for every slot, even if the slots are not distinct. -/
theorem obtainSetup : Obtain := by
  intro n Γ X r r' i h k v p A line a body
  refine pad (chooseAll (d:=2^240+2^57) line.input A line (by rw [depth_rename]; exact a.price) ?_) (by decide)
  intro m Δ f j L Z l D M w b s _
  rw [Line.rename_comp]
  exact body j L Z l D M w b s

/-- The extra register z may code a proposed counterexample to a
substitution or renaming computation. It is chosen before the search
limit and after the line is known. -/
theorem searchAbove (lift : Lifted) (loc : Local p) (A : Base Γ)
    (line : Probe.LineData Γ X r r' i h k v) (nz : AddSeed.Pf Γ (number z) 0)
    (fail : ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
      Force.extend g Γ Δ → ∀ L Z l D M, Probe.Bounded Δ L (g X) (g i) (g h) (g k) (g v) →
      AddSeed.Pf Δ (.mem (g z) L) 0 →
      Pf Δ (Probe.bad p L Z (g X) l D M (g i) (g h) (g k) (g v)) (2^239)) :
    Pf Γ (rename (fun _ => X) (Line.searchF (report p))) (2^241) := by
  refine pad (chooseAll (d:=2^240+2^57) nz A line (by rw [depth_rename]; exact loc.price) ?_)
    (by decide)
  intro m Δ g j L Z l D M w b s sz
  rw [Line.rename_comp]
  exact s.apply (A.map j) loc (fail j L Z l D M s.bound sz) (lift (A.map j) loc s)

theorem fromLifted (lift : Lifted) : Probe.Shared := shared obtainSetup lift

end Q5Bounds.Frontend.SetProof.Row.Rejection.Trail
end
