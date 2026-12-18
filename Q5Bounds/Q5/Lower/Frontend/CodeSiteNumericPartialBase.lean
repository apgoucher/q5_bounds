import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoin
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericBinderRead

/-! # One bounded answer table for a partial family

A packet witnesses a finite accepted table for one child or for all
children below an internal bound. No size bound on the table is fixed
until after its existential elimination.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K pad ap carry get extra fit room)
open Row.Rejection.Trail (Fits done)
open Rest (child childSize childrenSize childMap)
open private Line.rename_ex Line.rename_number Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {W y a i j b u r A B C : Fin n} {Q : HF.Formula n}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {many : Bool}

theorem sizeGood : depth (combined Rest.rest) ≤ 330 := by
  have each : ∀ p ∈ rows, depth p ≤ 300 := by
    intro p hp
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact tailSize.trans (by decide)
    · exact nextSize.trans (by decide)
    · exact negSize.trans (by decide)
    all_goals exact (GateKind.rowSize _).trans (by decide)
  have t : depth (bundle rows Rest.rest) ≤ 321 := bundleSize each Rest.small
  have h := basicSize
  rw [combined,specification,depth_and]
  omega

attribute [local irreducible] combined Rest.rest

def result (many : Bool) (W y a i b : Fin n) :=
  if many then Rest.children true W y a i b else child W y a i b

def fields (many : Bool) (W y a i b : Fin n) :=
  andF (finite W) (andF (accepts (combined Rest.rest) W) (result many W y a i b))

def packet (many : Bool) (y a i b : Fin n) :=
  ex (fields many 0 y.succ a.succ i.succ b.succ)

theorem resultMap (f : Fin n → Fin m) :
    rename f (result many W y a i b) = result many (f W) (f y) (f a) (f i) (f b) := by
  cases many
  · exact childMap ..
  simp only [result,Rest.children,if_true,rename,Line.rename_number,childMap]
  rfl

theorem fieldsMap (f : Fin n → Fin m) :
    rename f (fields many W y a i b) = fields many (f W) (f y) (f a) (f i) (f b) := by
  rw [fields,Line.rename_and,Line.rename_and,renameFinite,renameAccepts,resultMap]
  rfl

theorem packetMap (f : Fin n → Fin m) :
    rename f (packet many y a i b) = packet many (f y) (f a) (f i) (f b) := by
  rw [packet,Line.rename_ex,fieldsMap]
  rfl

theorem resultSize (many : Bool) (W y a i b : Fin n) :
    depth (result many W y a i b) ≤ 205 := by
  cases many
  · exact (childSize ..).trans (by decide)
  · exact childrenSize true ..

theorem fieldsSize (many : Bool) (W y a i b : Fin n) :
    depth (fields many W y a i b) ≤ 350 := by
  have f : depth (finite W) ≤ 100 := of_decide_eq_true rfl
  have r := resultSize many W y a i b
  have g := sizeGood
  rw [fields,depth_and,depth_and,accepts,depth_rename]
  omega

theorem packetSize (many : Bool) (y a i b : Fin n) :
    depth (packet many y a i b) ≤ 353 := by
  rw [packet,depth_ex]
  exact Nat.add_le_add_right (fieldsSize ..) _

theorem pack (ft : Pf Γ (finite W) d)
    (ok : Pf Γ (accepts (combined Rest.rest) W) d)
    (out : Pf Γ (result many W y a i b) e) :
    Pf Γ (packet many y a i b) (max d e+60) := by
  have p : Fits Γ (packet many y a i b) (max d e+60) := by
    unfold packet
    refine Fits.some (d:=max d e+48) W ?_
    rw [fieldsMap]
    exact ((done ft).and ((done ok).and (done out))).pad (by omega)
  exact p ((packetSize ..).trans (by decide))

theorem unpack (w : Pf Γ (packet many y a i b) d) (sq : depth Q ≤ 4000)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ W, Pf Δ (finite W) 0 →
      Pf Δ (accepts (combined Rest.rest) W) 0 →
      Pf Δ (result many W (f y) (f a) (f i) (f b)) 0 → Pf Δ (rename f Q) e) :
    Pf Γ Q (max d e+300) := by
  let F := finite (0 : Fin (n+1))
  let A := accepts (combined Rest.rest) (0 : Fin (n+1))
  let O := result many 0 y.succ a.succ i.succ b.succ
  let H := andF F (andF A O)
  let Θ := H :: Γ.map (rename Fin.succ)
  have j := Force.comp (Strong.bind Γ H) (Force.comp (Force.addContext Θ F)
    (Force.comp (Force.addContext _ A) (Force.addContext _ O)))
  have h : Pf Θ H 0 := get List.mem_cons_self
  have u := go j 0 (get (.tail _ (.tail _ List.mem_cons_self)))
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have sm : depth H ≤ 350 := fieldsSize ..
  have z := h.right (fit (sm.trans (by decide)))
  have c : price (andF A O) ≤ K := fit (by unfold H at sm; rw [depth_and] at sm;omega)
  have v := ((u.inlineProof (extra A (extra F (z.right c)))).inlineProof
    (extra F (z.left c))).inlineProof (h.left (fit (sm.trans (by decide))))
  exact pad (w.exE (p:=H) (q:=Q) v (room (by rw [depth_ex];omega)) (room sq)) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Prefix
end
