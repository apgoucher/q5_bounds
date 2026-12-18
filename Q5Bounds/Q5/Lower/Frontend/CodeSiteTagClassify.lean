import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBranch
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagClose
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagTester

/-! # A common limit for the fixed axiom and schema tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open MatrixEval.RejectPath
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Strong (Pf pad carry get ap extra)
open Trail (Fits Stage)
open Probe.Logic (stage)
open Row.MP (sat)
open Row.MP.Witness.Mismatch (short)
open private Line.rename_number Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin 17 → Fin n} {g : Fin n → Fin m} {s : Fin 6 → Fin n} {G : HF.Formula 1}
  {σ z L Z l D M c : Fin n} {Λ : List (HF.Formula 0)}

open private miss from Q5Bounds.Q5.Lower.Frontend.CodeSiteTagBranch

private theorem atHeader (fixed : FixedRead G Λ) (A : Supplied Γ G s Λ)
    (b : Probe.Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (r : LineAt Γ f) (tag : Pf Γ (numeralF (f 5) 27) 0)
    (num : AddSeed.Pf Γ (number (f 10)) 0) (line : Pf Γ (pairAt head (f 11) (f 10)) 0)
    (live : Pf Γ (.mem σ (s 2)) 0)
    (no : Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0)
    (table : Counter Γ f z) (under : AddSeed.Pf Γ (.mem z L) 0) :
    Pf Γ (Probe.bad TheoryCode.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4))
      (2^243+2^239) := by
  let U := andF (number 0) (pairF 0 (f 10).succ (f 6).succ)
  let Θ := U :: Γ.map (rename Fin.succ)
  have e := Strong.bind Γ U
  have w : AddSeed.Pf Θ U 0 := AddSeed.get List.mem_cons_self
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,Row.MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Probe.Parts Θ 0 (f 10).succ (f 6).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.pad (DecoderArithmetic.Values.num e num) (by decide),
      AddSeed.pad (w.right sm) (by decide)⟩
  have t := carry e tag
  rw [Line.rename_num] at t
  have neg := carry e no
  rw [rename,Row.MP.satMap,rename] at neg
  have absent := table e L.succ Z.succ l.succ D.succ M.succ 0 (b.map e) a
    (DecoderArithmetic.Values.carry e under)
  have wrong := miss (f:=Fin.succ ∘ f) (s:=Fin.succ ∘ s) (σ:=σ.succ)
    (L:=L.succ) (Z:=Z.succ) (l:=l.succ) (D:=D.succ) (M:=M.succ) (c:=0)
    fixed (A.map e) (b.map e) a (carry e live) neg absent
  have denied : Pf Θ (rename Fin.succ
      (Probe.bad TheoryCode.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4))) (2^243+1000) := by
    rw [Probe.badMap]
    exact pad (report (f:=Fin.succ ∘ f) (L:=L.succ) (Z:=Z.succ)
      (l:=l.succ) (D:=D.succ) (M:=M.succ) (c:=0)
      (A.basis.map e) (b.map e) (r.map e) a t wrong) (by decide)
  have hd := readHeader A.basis r line
  exact pad (hd.exE (p:=U) (q:=Probe.bad TheoryCode.bad L Z (f 12) l D M
     (f 11) (f 6) (f 5) (f 4)) denied
    (Strong.room ((short ..).trans (by decide))) (Probe.localPrice fits ..)) (by decide)

theorem Counter.map (v : Counter Γ f z) (e : Force.extend g Γ Δ) :
    Counter Δ (g ∘ f) (g z) :=
  fun u => v (Force.comp e u)

private theorem deny (fixed : FixedRead G Λ) (scheme : SchemeRead G Λ) (A : Supplied Γ G s Λ)
    (tag : Pf Γ (numeralF (f 5) 27) 0)
    (num : AddSeed.Pf Γ (number (f 10)) 0) (line : Pf Γ (pairAt head (f 11) (f 10)) 0)
    (live : Pf Γ (.mem σ (s 2)) 0) (test : Probe.Tester TheoryCode.bad Γ f)
    (no : Pf Γ ((sat (s 2) (s 3) (f 10) σ).imp .bot) 0) :
    Pf Γ .bot (2^243+2^241) := by
  refine scheme (f:=f) A num live no ?_
  intro m Δ g e z nz q
  refine pad (test.run (d:=2^243+2^239) e nz ?_) (by decide)
  intro w Θ h i L Z l D M b p t
  have k := Force.comp e i
  have tagged := carry k tag
  rw [Line.rename_num] at tagged
  have row := carry k line
  rw [Children.renamePairAt] at row
  have neg := carry k no
  rw [rename,Row.MP.satMap,rename] at neg
  have mn := DecoderArithmetic.Values.num k num
  exact atHeader (f:=h ∘ g ∘ f) (s:=h ∘ g ∘ s) (σ:=h (g σ))
    (L:=L) (Z:=Z) (l:=l) (D:=D) (M:=M)
    fixed (A.map k) b p tagged mn row
    (carry k live) neg (q.map i) t

theorem classify (fixed : FixedRead G Λ) (scheme : SchemeRead G Λ) : ReadAt G Λ := by
  intro n Γ s i y σ v h k z A r tag num live line law
  let f := registers (s 1) (s 5) v i y σ h k z
  let N := (sat (s 2) (s 3) y σ).imp .bot
  have test := tester (f:=f) fits r law
  have e := Force.addContext Γ N
  have out := deny (f:=f) (s:=s) (σ:=σ) fixed scheme (A.map e) (extra N tag)
    (AddSeed.extra N num) (extra N line) (extra N live) (test.map e) (get List.mem_cons_self)
  apply out.impI.classical.enlarge
  · simp only [N,price,depth,Strong.K,Row.MP.satDepth]; decide
  · decide

theorem discharge {Ω : List (HF.Formula 1)} (inc : ∀ u ∈ Parse.extras, u ∈ Ω)
    (laws : ∀ p ∈ Λ, closedAtInput p ∈ Ω)
    (small : depth G ≤ 2^245) (fixed : FixedRead G Λ) (scheme : SchemeRead G Λ) :
    Pf (history (HistoryAgreement.background Ω) G)
      (rename (SetArithmetic.two 0 1) Line.theoryF) stageCost :=
  finish inc laws small (classify fixed scheme)

end Q5Bounds.Frontend.SetProof.Prepared.Tag
end
