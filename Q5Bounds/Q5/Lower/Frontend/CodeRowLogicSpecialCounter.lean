import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicSpecialKind
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicReflRequest
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicAccept

/-! # Testing a closed countertable against a requested row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf pad get ap extra fit room carry)
open HistoryAgreement.Graph (Ground)
open DecoderArithmetic (Build done)
open Source.Forcing.Arithmetic.Test (numeralF)
open Children (up bindSlots)
open MP (sat satDepth satMap)
open Recognize (site)
open MatrixEval.RejectPath (Pattern)
open private Line.rename_ex Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d j : Nat} {Γ : List (HF.Formula n)}
  {U D T σ τ x y a l v : Fin n} {f : Fin 17 → Fin n}
open MatrixEval (P E)
open MatrixEval.RejectPath
open MP.Witness.Reach (Base)
open Trail (Fits Stage Small)
open Calc (Tree)
variable {L Z l' M c t r u o : Fin n}
variable {b z w : Fin n}

open Source.Forcing.Arithmetic.Test (pairF)
open MP.Witness.Mismatch (indexMap short)
open private Probe.localInstance from Q5Bounds.Q5.Lower.Frontend.CodeRowTransferReport
variable {k : Nat}

/-- The code s bounds the countertable. The search can pick a larger L
after all data for the proposed countertable have been constructed. -/
def Missing (Γ : List (HF.Formula n)) (f : Fin 17 → Fin n)
    (k : Nat) (t x y s : Fin n) : Prop :=
  ∀ {m : Nat} {Δ : List (HF.Formula m)} {g : Fin n → Fin m},
    Force.extend g Γ Δ → Base Δ → ∀ L Z l D M c o a b z w,
    Bounded Δ L (g (f 12)) (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4)) →
    Parts Δ c (g (f 10)) (g (f 6)) → AddSeed.Pf Δ (.mem (g s) L) 0 →
    AddSeed.Pf Δ (number o) 0 → AddSeed.Pf Δ (numeralF o k) 0 →
    Room Δ L (if k = 0 then o else g t) o (g x) (g y) a b z w →
    Fits Δ (queryStage.view (querySlots (g ∘ f) L Z l D M c
      (if k = 0 then o else g t) o (g x) (g y) a b z w) (Inst.missing k)) (2^232+2^226)

variable {s : Fin n}

private theorem queryDepth (L Z X l D M i h k v : Fin n) :
    depth (bad Inst.bad L Z X l D M i h k v) ≤ 2^245 := by
  have a := Trail.Prepared.start
  have b := (((((((a.push 2).push 3).push 4).push 5).push 6).push 7).push 8)
  have h : depth (bad Inst.bad L Z X l D M i h k v) ≤
      1000 + 400 * Line.ScreenDepth.cost Inst.bad :=
    b.bound (pack v k h i M D l L Z X) Inst.bad
  have q := Probe.localInstance
  unfold Trail.Local at q
  omega

private theorem Query.atTag (q : Query Γ f k t x y) (e : Force.extend f seeded Γ)
    (miss : Missing Γ f k t x y s)
    (r : Bounded Γ L (f 12) (f 11) (f 6) (f 5) (f 4))
    (line : LineData Γ (f 12) (f 16) (f 7) (f 11) (f 6) (f 5) (f 4))
    (head : Parts Γ c (f 10) (f 6)) (ss : AddSeed.Pf Γ (.mem s L) 0) :
    Pf Γ (bad Inst.bad L Z (f 12) l D M (f 11) (f 6) (f 5) (f 4)) (2^232+2^226+2048+2^230) := by
  obtain ⟨j,small,sj,tag⟩ := q.tag
  refine atKind (d:=2^232+2^226+2048) (lookupBase.map e) small sj r.nl r.label tag (queryDepth ..) ?_
  intro m Δ g i o no lit so
  have B := lookupBase.map (Force.comp e i)
  obtain ⟨a,b,z,w,room,ask⟩ := q.ask i B (g L) (g Z) (g l) (g D) (g M) (g c) o
    (r.map i) (line.map i) (head.map i) no lit so
  have deny := miss i B (g L) (g Z) (g l) (g D) (g M) (g c) o a b z w
    (r.map i) (head.map i) (DecoderArithmetic.Values.carry i ss) no lit room
  rw [badMap]
  exact report (f:=g ∘ f) (L:=g L) (Z:=g Z) (l:=g l) (D:=g D) (M:=g M) (k:=k) B (r.map i) (line.map i) (head.map i) room q.large
    no.arithmetic lit.arithmetic ask deny

theorem Query.reject (q : Query Γ f k t x y) (hf : Force.extend f seeded Γ)
    (test : Tester Inst.bad Γ f) (ns : AddSeed.Pf Γ (number s) 0)
    (miss : Missing Γ f k t x y s) : Pf Γ .bot (transferCost - 2^224) := by
  refine pad (test.refute (d:=2^232+2^226+2^230+2^229+10000) ns ?_) (by decide)
  intro m Δ g e L Z l D M b r sz
  let U := andF (number 0) (pairF 0 (g (f 10)).succ (g (f 6)).succ)
  let Θ := U :: Δ.map (rename Fin.succ)
  let N := number (g (f 10)).succ
  have bnd := Strong.bind Δ U
  have u := Force.comp bnd (Force.addContext Θ N)
  have w : AddSeed.Pf (N :: Θ) U 0 := AddSeed.get (.tail _ List.mem_cons_self)
  have sm : price U ≤ AddSeed.K := by
    simp only [U,price,depth_and,MP.Tag.size,DecoderLookup.numberDepth]
    decide
  have a : Parts (N :: Θ) 0 (g (f 10)).succ (g (f 6)).succ :=
    ⟨AddSeed.pad (w.left sm) (by decide),AddSeed.get List.mem_cons_self,
      AddSeed.pad (w.right sm) (by decide)⟩
  have v := Force.comp e u
  let Q := bad Inst.bad L Z (g (f 12)) l D M (g (f 11)) (g (f 6)) (g (f 5)) (g (f 4))
  have denied : Pf (N :: Θ) (rename Fin.succ Q) (2^232+2^226+2048+2^230) := by
    unfold Q
    rw [badMap]
    have q' := q.map v
    have m' : Missing (N::Θ) ((Fin.succ ∘ g) ∘ f) k (g t).succ (g x).succ (g y).succ (g s).succ := by
      intro h Λ j i
      exact miss (Force.comp v i)
    have sz' := DecoderArithmetic.Values.carry u sz
    have out := Query.atTag (f:=((Fin.succ ∘ g) ∘ f)) (s:=(g s).succ)
      (L:=L.succ) (Z:=Z.succ) (l:=l.succ) (D:=D.succ) (M:=M.succ)
      q' (Force.comp hf v) m' (b.map u) (r.map u) a sz'
    exact out
  have hd := carry (Force.comp hf e) decoderHeader
  rw [indexMap] at hd
  have num : Pf Θ N 512 := MP.numMap (f:=Fin.succ ∘ g ∘ f) (a:=10) (Force.comp (Force.comp hf e) bnd) rootNum
  have h := denied.inlineProof num
  exact pad (hd.exE (p:=U) (q:=Q) h
    (Strong.room ((short ..).trans (by decide))) (localPrice Probe.localInstance ..)) (by decide)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic.Special
end
