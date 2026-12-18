import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveConj

/-! # Opening the existential under the decoder's actual assignment

Assume a refutation at every putative answer. Each stack extension
then refutes the conjunction of its guard and body. The decoder turns
these refutations back into a universal, contradicting the root.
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

open Row.Rejection.Probe
open Row.Rejection.Gate (binary constant)
open Row.MP (sat satDepth satMap)
open Row.Propositional (law lawSize)
open MatrixEval.RejectPath (Pattern)
open HistoryAgreement.Graph (Ground)
open Strong (ap)
open GuardRewrite (Bi)
open private Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.neg
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.bot
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.conj
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.imp
  Q5Bounds.Q5.Lower.MatrixEval.RejectRoot.all
  from Q5Bounds.Q5.Lower.RejectRoot
open MatrixEval.RejectRoot (neg bot conj imp all)
variable {σ U D t a y : Fin n} {q v : Pattern}

open Row.Rejection (vary onStacks onStacksSize)
open Row.Rejection.Gate (universal)
open Row.Rejection.Term (inRegion)

private theorem eliminate (A : Base Γ) (G : Ground Γ U) (live : Pf Γ (.mem σ U) 8192)
    (na : Pf Γ (number a) 0) (tree : Logic.Read Γ b b b b (shell .x) a)
    (accepted : Pf Γ (sat U D a σ) 0)
    (body : ∀ {l} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
      Force.extend g Γ Δ → ∀ w τ c, Pf Δ (.mem w (g U)) 0 → Pf Δ (ordered w (g σ) τ) 0 →
      Pf Δ (.mem τ (g U)) 8192 → Pf Δ (number c) 0 →
      Logic.Read Δ (g b) (g b) (g b) (g b) guard c →
      Pf Δ (sat (g U) (g D) c τ) (2^233+100) →
      Pf Δ (sat (g U) (g D) (g b) τ) (2^233+100) → Pf Δ .bot d) :
    Pf Γ .bot (max d (2^234)+10000) := by
  obtain ⟨y,ny,rest,bi⟩ := deny (q:=all (neg (conj guard .x))) A G live na tree D
  have bad := bi.use accepted (by simp only [price,Strong.K,depth,satDepth];decide)
  cases rest with
  | @pair t x _ _ _ nt nx pair tag child =>
    cases tag with
    | lit op =>
      have law' := universal (D:=D) A G live (pad ny (by decide)) (pad nt (by decide))
        (pad nx (by decide)) op pair
      have cost := lawSize (show depth (sat U D y σ) ≤ 800 from by rw [satDepth];decide)
        ((onStacksSize U D x σ).trans (by decide))
      have step : Pf Γ (onStacks U D x σ) (max d (2^234)+100+9000) := by
        refine vary (d:=max d (2^234)+100) G live ?_
        intro l Δ g e w τ uw h lτ
        obtain ⟨z,nz,p,k⟩ := deny (q:=conj guard .x) (A.map e) (G.map e) lτ
          (Row.MP.numMap e nx) (child.map e) (g D)
        let Q := sat (g U) (g D) z τ
        let j := Force.addContext Δ Q
        obtain ⟨c,nc,t,r,o⟩ := conjuncts (q:=guard) (b:=g b) (D:=g D) (a:=z) (σ:=τ)
          ((A.map e).map j) ((G.map e).map j) (extra Q lτ) (extra Q nz) (p.map j)
          (get List.mem_cons_self)
        have out := body (g:=id ∘ g) (Force.comp e j) w τ c (extra Q uw) (extra Q h) (extra Q lτ) nc t r o
        have no : Pf Δ (Q.imp .bot) (d+2) :=
          out.impI.enlarge (by simp only [price,Strong.K,Q,depth,satDepth];decide) le_rfl
        exact pad (k.symm.use no (by simp only [price,Strong.K,depth,satDepth];decide)) (by omega)
      exact pad (ap bad (ap (law'.right (fit (cost.trans (by decide)))) step)) (by omega)

variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {ν z p : Fin n}

theorem takeGuard (B : Input Γ G s x z p u a ν) (tree : Logic.Read Γ b b b b (shell .x) a)
    (body : ∀ {l} {Δ : List (HF.Formula l)} {g : Fin n → Fin l},
      Force.extend g Γ Δ → ∀ w τ c, Pf Δ (.mem w (g (s 2))) 0 → Pf Δ (ordered w (g ν) τ) 0 →
      Pf Δ (.mem τ (g (s 2))) 0 → Pf Δ (.mem (g ν) (g (s 2))) 0 → Pf Δ (number c) 0 →
      Logic.Read Δ (g b) (g b) (g b) (g b) guard c →
      Pf Δ (sat (g (s 2)) (g (s 3)) c τ) 0 →
      Pf Δ (sat (g (s 2)) (g (s 3)) (g b) τ) 0 → Pf Δ .bot d) :
    Pf Γ .bot (d+2^235) := by
  have live := inRegion B.book.ground (pad B.nν (by decide))
  refine pad (eliminate (d:=d+2^234) B.book.basis B.book.ground (pad live (by decide))
    B.na tree B.sat ?_) (by omega)
  intro l Δ g e w τ c uw ord lt nc q guardSat resultSat
  let P := sat (g (s 2)) (g (s 3)) c τ
  let R := sat (g (s 2)) (g (s 3)) (g b) τ
  let U := HF.Formula.mem τ (g (s 2))
  let V := HF.Formula.mem (g ν) (g (s 2))
  let Θ := P :: R :: U :: V :: Δ
  have k : Force.extend id Δ Θ :=
    fun _ j => .tail _ (.tail _ (.tail _ (.tail _ (Force.sameContext Δ _ j))))
  have r := body (g:=id ∘ g) (Force.comp e k) w τ c (carry k uw) (carry k ord)
    (get (.tail _ (.tail _ List.mem_cons_self))) (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (Row.MP.numMap k nc) (q.map k) (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  have supply : ∀ z ∈ Θ, Pf Δ z (2^233+100) := by
    simp only [Θ,List.forall_mem_cons]
    exact ⟨guardSat,resultSat,pad lt (by decide),pad (carry e live) (by decide),fun _ h => get h⟩
  exact pad (r.supplyAll le_rfl supply) (by omega)
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root
end
