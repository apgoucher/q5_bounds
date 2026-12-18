import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryImage
import Q5Bounds.Q5.Lower.Frontend.CodeEquationUnion
import Q5Bounds.Q5.Lower.Frontend.CodePreparedBlock

/-! # Pulling a triple back through the image graph

Open the received triple at a code z. Its membership in the image
supplies an original triple and three graph entries together with a
second reading of z. Compare the outer pairs and then the inner pairs.
Substituting the resulting coordinates in the entries identifies their
targets with the received slots. The original slots stay local to the
seven existential binders.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image

open Q5Bounds.Q5.Lower
open Q5Bounds.Choice.SetForcing
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force
open Order.Compose (Hit)
open GraphKit (depth depth_rename)
open SetArithmetic (rename three)
open Certificate (tripleF)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {B g F H G p x y j z a b c a' b' c' k : Fin n}
    {X : HF.Formula n}

private theorem relabel (E : Order.EqEnv Γ) (e : Pf Γ (.eq a' p) 4096)
    (t : Pf Γ (entry F a a') 144) : Pf Γ (entry F a p) (2^220) := by
  have h : ∀ i, Pf Γ (.eq (three F a a' i) (three F a p i)) 4096 :=
    Fin.cases (pad (E.refl F) (by decide)) (Fin.cases (pad (E.refl a) (by decide))
      (Fin.cases e (fun i => i.elim0)))
  let A := entry (0 : Fin 3) 1 2
  have s : depth A ≤ 40 := by decide
  have u : Pf Γ ((entry F a a').imp (entry F a p)) (4096+69+12*depth A) :=
    E.substitute A (s.trans (by decide)) (three F a a') (three F a p) h
  exact pad (ap u t) (by omega)

private theorem compareCode (E : Order.EqEnv Γ)
    (l : Pf Γ (VonNeumannArithmetic.ordered a' k z) 144) (r : Pf Γ (VonNeumannArithmetic.ordered p j G) 48)
    (eq : Pf Γ (.eq G z) d) :
    Pf Γ (.eq a' p) (d+1168) ∧ Pf Γ (.eq k j) (d+1168) := by
  let P := VonNeumannArithmetic.ordered a' k z
  have t := Atoms.Equation.comparePairs (x:=a') (y:=k) (j:=z)
    (E.push P) (get List.mem_cons_self) (Order.extra P r) (Order.extra P eq)
  exact ⟨pad (t.1.inlineProof l) (by omega),pad (t.2.inlineProof l) (by omega)⟩

private theorem recover (E : Order.EqEnv Γ)
    (i : Pf Γ (VonNeumannArithmetic.ordered x y j) 48) (o : Pf Γ (VonNeumannArithmetic.ordered p j z) 48)
    (r : Pf Γ (row g F H z a b c a' b' c' k) 0) :
    Pf Γ (tripleF g a b c) 512 ∧ Pf Γ (entry F a p) (2^220) ∧
    Pf Γ (entry H b x) (2^220) ∧ Pf Γ (entry H c y) (2^220) := by
  have q := Hit.mk r (by rw [rowDepth]; decide)
  have t := q.right
  have l := t.right
  have s := l.right
  have u := s.right
  have v := u.left.pf
  have w := u.right.pf
  obtain ⟨ap',kj⟩ := compareCode E (pad w (by decide)) o (E.refl z)
  obtain ⟨bx,cy⟩ := compareCode E (pad v (by decide)) i (E.symm kj)
  exact ⟨pad (q.left.pf) (by decide),
    relabel E (pad ap' (by decide)) (pad (t.left.pf) (by decide)),
    relabel E (pad bx (by decide)) (pad (l.left.pf) (by decide)),
    relabel E (pad cy (by decide)) (pad (s.left.pf) (by decide))⟩

private theorem imageWitness (h : Pf Γ (describe B g F H G) 0)
    (m : Pf Γ (.mem z G) 48) : Pf Γ (test g F H z) 73 := by
  have spec := Hit.mk (atCode h z) (by
    simp only [Order.Compose.iffF,GraphKit.depth_and,depth,testDepth]
    decide)
  exact (spec.left.ap m).right.pf

theorem pull (eqs : Order.EqEnv Γ) (h : Pf Γ (describe B g F H G) 0)
    (u : Pf Γ (tripleF G p x y) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a b c, Pf Δ (tripleF (f g) a b c) 512 →
        Pf Δ (entry (f F) a (f p)) (2^220) → Pf Δ (entry (f H) b (f x)) (2^220) →
        Pf Δ (entry (f H) c (f y)) (2^220) → Pf Δ (rename f X) (30*T))
    (sm : depth X ≤ 100) : Pf Γ X (31*T) := by
  refine pad (Atoms.Equation.openTriple (a:=X) (d:=30*T+339)
    (pad u (by decide)) (sm.trans (by decide)) ?_) (by decide)
  intro m Δ f i j z inner outer mem
  have h' := carry i h
  rw [renDescribe] at h'
  have t := imageWitness h' mem
  let P := row (up (f g)) (up (f F)) (up (f H)) (up z) 6 5 4 3 2 1 0
  let D := P :: Δ.map (rename (Prepared.shiftSlots m 7))
  have l : Force.extend up Δ D := fun _ b => .tail _ (List.mem_map_of_mem b)
  have e := comp i l
  have s : Pf D (VonNeumannArithmetic.ordered (up (f x)) (up (f y)) (up j)) 48 := carry l inner
  have r : Pf D (VonNeumannArithmetic.ordered (up (f p)) (up j) (up z)) 48 := carry l outer
  have a : Pf D P 0 := get List.mem_cons_self
  obtain ⟨old,moved,first,second⟩ := recover (eqs.map e) s r a
  have out := go e 6 5 4 old moved first second
  refine Prepared.openBlock (m:=7) (u:=P) (v:=rename f X) (d:=73) (e:=30*T) t ?_ ?_ ?_
  · rw [Line.rename_comp]
    exact out
  · change price (test (f g) (f F) (f H) z) + 64 ≤ K
    rw [price,testDepth]
    decide
  · rw [price,depth_rename]
    unfold K
    omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
