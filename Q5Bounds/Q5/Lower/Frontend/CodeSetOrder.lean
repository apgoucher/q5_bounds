import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderRead

/-! # Constructing graph entries and reflexivity from Pairing -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF carrierF edgeF setF dep_relation dep_edge dep_set)
open Force (Pf K get ap pad)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {s C D : Fin n}

private theorem twoWitnesses {b : HF.Formula (n+2)} (p q : Fin n)
    (t : Pf Γ (rename (atSlot q) (rename (Fin.cases 0 (Fin.succ ∘ atSlot p)) b)) d)
    (h : depth (ex (ex b)) ≤ 420) : Pf Γ (ex (ex b)) (d+24) := by
  refine Deriv.exI p ?_ (fits (h.trans (by decide)))
  rw [Line.rename_ex]
  refine Deriv.exI q t (fits ?_)
  simp only [depth_ex,depth_rename] at h ⊢
  omega

private theorem join {a b c : HF.Formula n} (x : Pf Γ a 0) (y : Pf Γ b d)
    (z : Pf Γ c d) (ha : depth a ≤ 60) (hb : depth b ≤ 380) (hc : depth c ≤ 380) :
    Pf Γ (andF a (andF b c)) (d+48) := by
  have r : depth (andF b c) ≤ 400 := by rw [depth_and]; omega
  have h : depth (andF a (andF b c)) ≤ 430 := by rw [depth_and]; omega
  exact pad (x.andI (y.andI z (fits (r.trans (by decide)))) (fits h)) (by omega)

private theorem putBody {z p q : Fin n} (ord : Pf Γ (ordered p q z) 0)
    (pq : Pf Γ (relationF s p q) d) (qq : Pf Γ (relationF s q q) d) :
    Pf Γ (ex (ex (body s z))) (d+72) := by
  refine twoWitnesses (d:=d+48) p q ?_ (bodyDepth s z)
  rw [fillBody]
  exact join ord pq qq (of_decide_eq_true rfl) (dep_relation ..) (dep_relation ..)

theorem Frame.write {p q : Fin n} (a : Frame Γ s C D) (h : pairLaw n ∈ Γ)
    (pq : Pf Γ (relationF s p q) d) (qq : Pf Γ (relationF s q q) d) :
    Pf Γ (entry D p q) (max d 512 + 256) := by
  let uv := ordered p.succ q.succ 0
  let Δ := uv :: Γ.map (rename Fin.succ)
  have pp := Force.carry (added uv Γ) pq
  have vv := Force.carry (added uv Γ) qq
  rw [renameRelation] at pp vv
  have ord : Pf Δ uv 0 := get List.mem_cons_self
  have edge := ap ((a.openedAt uv).inEdges 0) (putBody ord pp vv)
  have w := ord.andI edge (of_decide_eq_true rfl)
  have z := w.exFresh (of_decide_eq_true rfl)
  exact pad ((makePairs h p q).exE (q:=entry D p q) z (of_decide_eq_true rfl)
    (of_decide_eq_true rfl)) (by omega)

theorem openedPair (h : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω) :
    pairLaw 17 ∈ opened Ω :=
  .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) (pairIn h))

theorem refl (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω) :
    Pf (Atoms.context Ω) Atoms.reflexivity (2^238) := by
  apply atStage (of_decide_eq_true rfl)
  change Pf (opened Ω) ((HF.Formula.mem 1 6).imp (entry 7 1 1)) _
  have a := (frame (Ω:=Ω)).push (.mem 1 6)
  have u := a.diagonal 1 List.mem_cons_self
  have edge := a.write (.tail _ (openedPair pair)) u u
  exact edge.impI.enlarge (of_decide_eq_true rfl) (by decide)

/-! Open deductions needed about the recursive order -/
/-- The extra slots for the height and the pair components are independent
of the original input, which remains in the last slot. -/
def base (k : Nat) (Ω : List (HF.Formula 1)) :=
  Ω.map (rename (fun _ => Fin.last k))

/-- Neither law mentions the chosen carrier or graph. The first expresses
invariance of the relation under decoding a Kuratowski pair. The second is
the recursive order's composition law at a last height. -/
structure Rules (Ω : List (HF.Formula 1)) : Prop where
  decode : Pf (base 6 Ω) ((ordered 1 2 3).imp ((ordered 4 5 3).imp
    ((relationF 0 4 5).imp (relationF 0 1 2)))) (2^230)
  compose : Pf (base 4 Ω) ((atHeight 0).imp ((relationF 0 1 2).imp
    ((relationF 0 2 2).imp ((relationF 0 2 3).imp (relationF 0 1 3))))) (2^230)

def Inputs (Ω : List (HF.Formula 1)) (Γ : List (HF.Formula n)) (z : Fin n) : Prop :=
  ∀ u ∈ Ω, rename (fun _ => z) u ∈ Γ

variable {z : Fin n}

theorem inputs : Inputs Ω (opened Ω) 16 := by
  intro u hu
  have a : last u ∈ raised Ω := List.mem_map_of_mem hu
  have b : rename Atoms.old (last u) ∈ Atoms.context Ω :=
    List.mem_map_of_mem (List.mem_cons_of_mem Prepare.site a)
  have c := added stage (Atoms.context Ω) _ b
  simp only [last,Line.rename_comp] at c
  exact c

theorem Inputs.push (a : Inputs Ω Γ z) (p : HF.Formula n) :
    Inputs Ω (p :: Γ) z :=
  fun _ h => .tail _ (a _ h)

theorem Inputs.next (a : Inputs Ω Γ z) (p : HF.Formula (n+1)) :
    Inputs Ω (p :: Γ.map (rename Fin.succ)) z.succ := by
  intro u hu
  have b := added p Γ _ (a _ hu)
  rw [Line.rename_comp] at b
  exact b

theorem Inputs.fill (a : Inputs Ω Γ z) (f : Fin (m+1) → Fin n) (e : f (Fin.last m) = z) :
    Force.extend f (base m Ω) Γ := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  rw [Line.rename_comp]
  subst z
  exact a v hv

theorem Rules.decodeAt (h : Rules Ω) (a : Inputs Ω Γ z) (s x y w p q : Fin n) :
    Pf Γ ((ordered x y w).imp ((ordered p q w).imp
      ((relationF s p q).imp (relationF s x y)))) (2^230) := by
  let f : Fin 7 → Fin n := Fin.cases s (Fin.cases x (Fin.cases y (Fin.cases w
    (Fin.cases p (Fin.cases q (fun _ => z))))))
  have u := Force.carry (a.fill f rfl) h.decode
  simp only [rename,renameOrdered,renameRelation] at u
  exact u

theorem Rules.composeAt (h : Rules Ω) (a : Inputs Ω Γ z) (b : Frame Γ s C D)
    (x y w : Fin n) : Pf Γ ((relationF s x y).imp ((relationF s y y).imp
      ((relationF s y w).imp (relationF s x w)))) (2^230+1) := by
  let f : Fin 5 → Fin n := Fin.cases s (Fin.cases x (Fin.cases y (Fin.cases w (fun _ => z))))
  have u := Force.carry (a.fill f rfl) h.compose
  simp only [rename,renameRelation,atHeight,Line.rename_comp] at u
  exact ap u b.last

/-! Recovering a recursive comparison from a stored graph entry -/
variable {x y u : Fin n}

private theorem elimR {p : HF.Formula (n+1)} {e : Nat} (a : Pf Γ (ex p) d)
    (t : Pf (p :: Γ.map (rename Fin.succ)) (relationF s.succ x.succ y.succ) e)
    (size : price (ex p) + 64 ≤ K) : Pf Γ (relationF s x y) (max d e + 48) := by
  refine a.exE ?_ size (room ((dep_relation ..).trans (by decide)))
  rw [renameRelation]
  exact t

private theorem ordNext (a : Pf Γ (ordered x y u) 24) (p : HF.Formula (n+1)) :
    Pf (p :: Γ.map (rename Fin.succ)) (ordered x.succ y.succ u.succ) 24 := by
  have b := Force.carry (added p Γ) a
  rw [renameOrdered] at b
  exact b

private theorem select {p q : Fin n} (h : Rules Ω) (a : Inputs Ω Γ z)
    (f : Pf Γ (ordered x y u) 24)
    (g : Pf Γ (andF (ordered p q u) (andF (relationF s p q) (relationF s q q))) 0)
    (cap : depth (andF (ordered p q u) (andF (relationF s p q) (relationF s q q))) ≤ 430) :
    Pf Γ (relationF s x y) (2^230+3) := by
  have t := g.left (fits cap)
  have w := g.right (fits cap)
  have r : depth (andF (relationF s p q) (relationF s q q)) ≤ 430 := by
    rw [depth_and] at cap
    omega
  exact ap (ap (ap (h.decodeAt a s x y u p q) f) t) (w.left (fits r))

private theorem readBody (h : Rules Ω) (a : Inputs Ω Γ z)
    (f : Pf Γ (ordered x y u) 24) (g : Pf Γ (ex (ex (body s u))) 155) :
    Pf Γ (relationF s x y) (2^230+99) := by
  let p := ex (body s u)
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := body s u :: Δ.map (rename Fin.succ)
  have r := bodyDepth s u
  have r₁ : depth (ex (body s u)) ≤ 430 := by
    rw [depth_ex] at r
    exact (Nat.le_add_right _ 3).trans
      (r.trans (by decide))
  have r₂ : depth (body s u) ≤ 430 := by rw [depth_ex] at r₁; omega
  have t : Pf Θ (body s u) 0 := get List.mem_cons_self
  have b := select h ((a.next p).next (body s u)) (ordNext (ordNext f p) (body s u)) t r₂
  have c : Pf Δ p 0 := get List.mem_cons_self
  have e := elimR (s:=s.succ) (x:=x.succ) (y:=y.succ) c b (room r₁)
  exact elimR g e (room (r.trans (by decide)))

theorem Frame.read (b : Frame Γ s C D) (h : Rules Ω) (a : Inputs Ω Γ z)
    (i : entry D x y ∈ Γ) : Pf Γ (relationF s x y) (2^230+147) := by
  let p := andF (ordered x.succ y.succ 0) (.mem 0 D.succ)
  let Δ := p :: Γ.map (rename Fin.succ)
  have g : Pf Δ p 0 := get List.mem_cons_self
  have f := g.left (of_decide_eq_true rfl)
  have m := g.right (of_decide_eq_true rfl)
  have e := ap ((b.openedAt p).fromEdges 0) m
  have j : Pf Γ (ex p) 0 := get i
  exact elimR j (readBody h (a.next p) f e) (of_decide_eq_true rfl)

/-! The order laws in the four fresh slots -/
private theorem combine {z : Fin n} (h : Rules Ω) (a : Frame Γ s C D) (i : Inputs Ω Γ z)
    (pair : pairLaw n ∈ Γ) (x y w : Fin n)
    (vy : HF.Formula.mem y C ∈ Γ) (vw : HF.Formula.mem w C ∈ Γ)
    (xy : entry D x y ∈ Γ) (yw : entry D y w ∈ Γ) :
    Pf Γ (entry D x w) (2^236) := by
  have t := ap (ap (ap (h.composeAt i a x y w) (a.read h i xy))
    (a.diagonal y vy)) (a.read h i yw)
  exact pad (a.write pair t (pad (a.diagonal w vw) (by decide))) (by decide)

theorem trans (pair : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω) (h : Rules Ω) :
    Pf (Atoms.context Ω) Atoms.transitivity (2^238) := by
  apply atStage (of_decide_eq_true rfl)
  let v : Fin 17 → HF.Formula 17 := fun x => .mem x 6
  let e : Fin 17 → Fin 17 → HF.Formula 17 := entry 7
  change Pf (opened Ω) ((v 1).imp ((v 2).imp ((v 3).imp
    ((e 3 2).imp ((e 2 1).imp (e 3 1)))))) _
  have a := (((((frame (Ω:=Ω)).push (v 1)).push (v 2)).push (v 3)).push (e 3 2)).push (e 2 1)
  have i := (((((inputs (Ω:=Ω)).push (v 1)).push (v 2)).push (v 3)).push (e 3 2)).push (e 2 1)
  have t := combine h a i (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (openedPair pair))))))
    3 2 1 (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
    (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    (.tail _ List.mem_cons_self) List.mem_cons_self
  exact t.impI.impI.impI.impI.impI.enlarge (of_decide_eq_true rfl) (by decide)

end Q5Bounds.Frontend.SetProof.Order
end
