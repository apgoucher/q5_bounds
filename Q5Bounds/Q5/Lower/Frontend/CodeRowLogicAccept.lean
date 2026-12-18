import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReport
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicLow
import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderHeader
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderGround
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportSharedMP

/-! # A scanner-approved logical line passes both tests

To refute a proposed counterexample, first receive the actual bound from
the scanner. Open the index witness of the decoded header. The two
positive tests are now ordinary hypotheses of the same continuation,
with the same limit and the same two extra registers.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (badLogic Pattern annotationCheck)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad)
open Trail (Fits Stage)
open Trail.Loaded (loaded)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
variable {n : Nat} {Γ : List (HF.Formula n)} {f : Fin 17 → Fin n}
  {L Z l D M c : Fin n} {j : Nat}

open MP.Witness.Mismatch (index indexMap short)
open Source.Forcing.Arithmetic.Test (pairF)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

private theorem inhibit {p q : HF.Formula n}
    (h : depth p ≤ 2^245 → depth q ≤ 2^245 → Pf (q :: p :: Γ) .bot (2^237)) :
    Fits Γ ((andF p q).imp .bot) (2^237+64) := by
  let T := andF p q
  intro sm
  have s : depth T ≤ 2^245 := by
    rw [depth] at sm
    unfold T; omega
  have cost : price T ≤ Strong.K := by unfold price Strong.K; omega
  have both : Pf (T :: Γ) T 0 := get List.mem_cons_self
  unfold T at s
  rw [depth_and] at s
  have b := h (by omega) (by omega)
  have w : Pf (q :: p :: T :: Γ) .bot (2^237) := by
    apply b.weaken
    intro a u
    rcases List.mem_cons.mp u with rfl|u
    · exact List.mem_cons_self
    rcases List.mem_cons.mp u with rfl|u
    · exact .tail _ List.mem_cons_self
    exact .tail _ (.tail _ (.tail _ u))
  have z := (w.inlineProof (extra p (both.right cost))).inlineProof (both.left cost)
  exact z.impI.enlarge (max_le le_rfl (by unfold price Strong.K T; omega)) (by decide)

private theorem Case.localize (B : Case Γ f (2^237))
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} (e : Force.extend g Γ Δ)
    {L Z l D M c : Fin m} (head : Parts Δ c (g (f 10)) (g (f 6)))
    (b : Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) :
    Fits Δ ((stage.view (slots (g ∘ f) L Z l D M c) checks).imp .bot) (2^237+64) := by
  let τ := slots (g ∘ f) L Z l D M c
  let p := stage.view τ (Pattern.select Pattern.logical 27)
  let q := stage.view τ annotationCheck
  let i := Force.comp (Force.addContext Δ p) (Force.addContext (p::Δ) q)
  refine inhibit (p:=p) (q:=q) ?_
  intro hp hq
  exact B (Force.comp e i) L Z l D M c (b.map i).nl (head.map i) (b.map i)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) hp hq

private theorem atHeader (hf : Force.extend f seeded Γ) (hj : j < 27)
    (tag : Pf Γ (numeralF (f 5) j) 0) (B : Case Γ f (2^237))
    {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m} (e : Force.extend g Γ Δ)
    (L Z l D M : Fin m)
    (b : Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
    (r : LineData Δ (g (f 12)) (g (f 16)) (g (f 7)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))) :
    Pf Δ (bad badLogic L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))
      (2^239) := by
  let U := andF (number 0) (pairF 0 (g (f 10)).succ (g (f 6)).succ)
  let Θ := U :: Δ.map (rename Fin.succ)
  let N := number (g (f 10)).succ
  have k := Strong.bind Δ U
  have u := Force.comp k (Force.addContext Θ N)
  have w : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Parts (N :: Θ) 0 (g (f 10)).succ (g (f 6)).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (w.right sm) (by decide)⟩
  have v := Force.comp e u
  have A := lookupBase.map (Force.comp hf v)
  have t := carry v tag
  rw [Line.rename_num] at t
  have denied : Pf (N :: Θ) (rename Fin.succ
      (bad badLogic L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)))) (2^238) := by
    rw [badMap]
    exact report (f:=((Fin.succ ∘ g) ∘ f)) (Z:=Z.succ) (l:=l.succ) (L:=L.succ) (D:=D.succ) (M:=M.succ) A (b.map u) (r.map u) a
      (logicLow A (r.map u).label hj t) (B.localize (Z:=Z.succ) (l:=l.succ) (D:=D.succ) (M:=M.succ) v a (b.map u))
  have hd := carry (Force.comp hf e) decoderHeader
  rw [indexMap] at hd
  have num : Pf Θ N 512 := MP.numMap (f:=Fin.succ ∘ g ∘ f) (a:=10) (Force.comp (Force.comp hf e) k) rootNum
  have h := denied.inlineProof num
  exact pad (hd.exE (p:=U) (q:=bad badLogic L Z (g (f 12)) l D M (g (f 11)) (g (f 6))
      (g (f 5)) (g (f 4))) h
    (Strong.room ((short ..).trans (by decide))) (localPrice Trail.logicLocal ..)) (by decide)

theorem eliminate (scan : Shared) (hf : Force.extend f seeded Γ) (hj : j < 27)
    (tag : Pf Γ (numeralF (f 5) j) 0) (body : Case Γ f (2^237)) :
    Pf Γ .bot (2^242) :=
  contradictLogic scan hf (atHeader hf hj tag body)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
