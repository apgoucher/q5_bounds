import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRoot
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveInput
import Q5Bounds.Q5.Lower.Frontend.CodeRowTrailRoom
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged
import Q5Bounds.Q5.Lower.Frontend.CodeRowReportBounds

/-! # Naming the five witnesses for the rejected root test

Split the matrix code, combine its payload with the proof's header, and
choose one upper bound for all five registers. The parser's input remains
available under the same extension as the new comparison test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename)
open Strong (Pf pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail (Stage Fits Small)
open Row.Rejection.Trail (start)
open Row.Rejection.Probe.Calc (Tree)
open MatrixEval (P E)
open MatrixEval.RejectRoot (badRoot)
open MatrixEval.Coding (pair)
open Row.Recognize (rejectAt)
open MatrixEval.RejectPath
variable {n d : Nat} {Γ : List (HF.Formula n)}
    {X w L i m h u b x r : Fin n}

open Row.Rejection.Trail (above)
open GraphKit (depth_ex)
open DecoderArithmetic (unpair)
open private Line.rename_comp Line.rename_number Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Row.Unary.Alignment.pair from Q5Bounds.Q5.Lower.Frontend.CodeRowShiftTagged
variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {ν z a p : Fin n}

theorem split (h : Pf Γ (Order.closed n unpair) (2^225))
    (nx : Pf Γ (number x) 0)
    (body : ∀ {l : Nat} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
      Force.extend g Γ Δ → ∀ i m, Row.Rejection.Probe.Parts Δ i m (g x) → Pf Δ .bot d) :
    Pf Γ .bot (d+2^226) := by
  change Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (DecoderArithmetic.Unpair.hit 0))))
    (2^225) at h
  have t := h.specialise x (by
    rw [price,depth,depth,DecoderArithmetic.Unpair.hitDepth,AddAdvance.numDepth]
    decide)
  rw [rename,Line.rename_number,DecoderArithmetic.Unpair.renameHit] at t
  let u := DecoderArithmetic.components (1 : Fin (n+2)) 0 (shiftSlots n 2 x)
  have r : Pf Γ (telescope n 2 u) (2^225+3) := pad (Strong.ap t nx) (by decide)
  have sm : price (telescope n 2 u)+64 ≤ Strong.K := by
    change price (DecoderArithmetic.Unpair.hit x)+64 ≤ Strong.K
    rw [price,DecoderArithmetic.Unpair.hitDepth]
    decide
  exact pad (openBlock (v:=.bot) r (body (Row.MP.Witness.into Γ x) 1 0 (Row.Rejection.Probe.Parts.atFork Γ x))
    sm (of_decide_eq_true rfl)) (by omega)

theorem combine (B : Input Γ G s x z p u a ν) (tag : Row.Rejection.Probe.Parts Γ i m x)
    (body : ∀ {l : Nat} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
      Force.extend g Γ Δ → ∀ b, Pf Δ (number b) 0 → Pf Δ (pairF (g m) (g p) b) 0 →
      Pf Δ .bot d) : Pf Γ .bot (d+4400) := by
  have h := Row.Unary.Alignment.pair B.book.basis
    (tag.right.enlarge (by decide) (by decide)) (pad B.np (by decide))
  refine pad (Row.Unary.Alignment.takeBoth (Q:=.bot) (d:=d) h
    (by rw [depth_ex,depth_and,Row.MP.Tag.size,DecoderLookup.numberDepth]; decide)
    (of_decide_eq_true rfl) ?_) (by omega)
  intro Δ j nb pair
  exact body j 0 nb pair

theorem Data.map {l} {Δ : List (HF.Formula l)} {g : Fin n → Fin l}
    (D : Data Γ X x r i m h u b) (k : Force.extend g Γ Δ) :
    Data Δ (g X) (g x) (g r) (g i) (g m) (g h) (g u) (g b) := by
  have map {x y z : Fin n} (p : AddSeed.Pf Γ (pairF x y z) 48) :
      AddSeed.Pf Δ (pairF (g x) (g y) (g z)) 48 := by
    have a := DecoderArithmetic.Values.carry k p
    rwa [Line.rename_pair] at a
  exact ⟨DecoderArithmetic.Values.num k D.nX,
    DecoderArithmetic.Values.num k D.nx,
    DecoderArithmetic.Values.num k D.nr,
    DecoderArithmetic.Values.num k D.ni,
    DecoderArithmetic.Values.num k D.nm,
    DecoderArithmetic.Values.num k D.nh,
    DecoderArithmetic.Values.num k D.nu,
    DecoderArithmetic.Values.num k D.nb,
    map D.req,map D.tag,map D.proof,map D.body⟩

def Loaded (Γ : List (HF.Formula n)) (X i m h u b : Fin n) (d : Nat) : Prop :=
  ∀ {l : Nat} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
    Force.extend g Γ Δ → ∀ L,
    Pf Δ (stage.view (slots (g X) (g X) L (g i) (g m) (g h) (g u) (g b)) test) (2^234) →
    Pf Δ .bot d

private theorem bounded (A : Base Γ) (v : Data Γ X x r i m h u b)
    (no : Pf Γ ((rejectAt X).imp .bot) 24)
    (nums : ∀ t ∈ [i,m,h,u,b], AddSeed.Pf Γ (number t) 0)
    (body : Loaded Γ X i m h u b d) : Pf Γ .bot (d+2^234) := by
  refine above (Q:=.bot) (d:=d) A [i,m,h,u,b] (nums i List.mem_cons_self)
    nums (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_
  intro l Δ g e L nL lt
  have sm (t : Fin n) (j : t ∈ [i,m,h,u,b]) : Small Δ L (g t) (2^230) := by
    have nt := DecoderArithmetic.Values.num e (nums t j)
    have r := Small.mkFrom (A.map e).facts (AddSeed.pad nt (by decide))
      (AddSeed.pad nL (by decide)) (AddSeed.pad (lt t j) (by decide))
    exact ⟨pad r.num (by decide),pad r.lt (by decide)⟩
  have ref := carry e no
  rw [rename,rejectAt,Line.rename_comp] at ref
  have pass := facts (A.map e) (v.map e) ref ((v.map e).nX.enlarge (by decide) le_rfl)
    (nL.enlarge (by decide) (by decide))
    (sm i List.mem_cons_self)
    (sm m (.tail _ List.mem_cons_self))
    (sm h (.tail _ (.tail _ List.mem_cons_self)))
    (sm u (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (sm b (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
  exact body e L pass.1

theorem load (B : Input Γ G s x z p u a ν) (tag : Row.Rejection.Probe.Parts Γ i m x)
    (nb : Pf Γ (number b) 0) (pair : Pf Γ (pairF m p b) 0)
    (body : Loaded Γ (s 1) i m p u b d) : Pf Γ .bot (d+2^234+48) := by
  let Δ := [number (s 1),number x,number (s 5),number i,number m,number p,number u,
    number b,pairF x (s 5) (s 1),pairF i m x,pairF p u (s 5),pairF m p b] ++ Γ
  have f : Force.extend id Γ Δ :=
    fun _ k => List.mem_append_right _ (Force.sameContext Γ _ k)
  have D : Data Δ (s 1) x (s 5) i m p u b :=
    ⟨AddSeed.get List.mem_cons_self,
    AddSeed.get (.tail _ List.mem_cons_self),
    AddSeed.get (.tail _ (.tail _ List.mem_cons_self)),
    AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))),
    AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))))))))⟩
  have nums : ∀ t ∈ [i,m,p,u,b], AddSeed.Pf Δ (number t) 0 := by
    simp only [List.forall_mem_cons]
    exact ⟨AddSeed.get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
      AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))),
      AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))),
      AddSeed.get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))))),by simp⟩
  have ready : Pf Δ .bot (d+2^234) := bounded (B.book.basis.map f) D
    (B.book.map f).no nums (fun e => body (Force.comp f e))
  have supply : ∀ q ∈ Δ, Pf Γ q 48 := by
    simp only [Δ,List.cons_append,List.nil_append,List.forall_mem_cons]
    exact ⟨pad B.book.num (by decide),pad B.nx (by decide),pad B.book.root (by decide),
      tag.left.enlarge (by decide) le_rfl,tag.right.enlarge (by decide) le_rfl,
      pad B.np (by decide),pad B.nu (by decide),pad nb (by decide),pad B.request (by decide),
      tag.eq.enlarge (by decide) le_rfl,pad B.upper (by decide),pad pair (by decide),
      fun _ h => get h⟩
  exact pad (ready.supplyAll le_rfl supply) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
