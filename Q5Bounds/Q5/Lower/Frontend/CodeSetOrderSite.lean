import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSyntax

/-! # Opening the last height and both order sets -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (relationF carrierF edgeF setF)
open Force (Pf K get)
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}

def atHeight (s : Fin n) := rename (fun _ => s) Link.lastHeight
def describes (p : HF.Formula 2) (C s : Fin n) := rename (two C s) (setF p)

def stage : HF.Formula 17 :=
  andF (atHeight 0) (andF (rename (fun _ => 0) Source.Forcing.Realize.cofinalHeads)
    (andF (describes carrierF 6 0) (andF (describes edgeF 7 0)
      (rename (two 8 0) GraphKit.NameTests.nameSet))))

def opened (Ω : List (HF.Formula 1)) :=
  stage :: (Atoms.context Ω).map (rename Fin.succ)

private theorem shape : rename Atoms.old Prepare.site = ex stage := by
  simp only [Prepare.site,Line.rename_comp,SetArithmetic.three_map,Link.orderF,
    Line.rename_ex,Line.rename_and,GraphKit.Premise.atIndex,SetArithmetic.two_map]
  rfl

private theorem small : depth (ex stage) ≤ 760 := by
  rw [← shape,depth_rename]
  have a : depth (andF Prepare.site (andF Prepare.checked Prepare.fixedNames)) ≤ 760 :=
    Link.data_depth
  rw [depth_and] at a
  omega

private theorem openAux {v : HF.Formula n} {b : HF.Formula (n+1)} {p : HF.Formula n}
    (mem : v ∈ Γ) (shapeEq : v = ex b) (bound : depth (ex b) ≤ 760) (cap : price p + 64 ≤ K)
    (a : Pf (b :: Γ.map (rename Fin.succ)) (rename Fin.succ p) (2^237)) :
    Pf Γ p (2^238) := by
  have h : Pf Γ v 0 := get mem
  rw [shapeEq] at h
  have cap₀ : price (ex b) + 64 ≤ K :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 bound) 24) 64).trans
      (by decide)
  exact (h.exE (q:=p) a cap₀ cap).enlarge le_rfl (by decide)

theorem atStage {p : HF.Formula 16} (cap : price p + 64 ≤ K)
    (a : Pf (opened Ω) (rename Fin.succ p) (2^237)) :
    Pf (Atoms.context Ω) p (2^238) :=
  openAux (Γ:=Atoms.context Ω) (p:=p) (b:=stage) (v:=rename Atoms.old Prepare.site)
    (List.mem_map_of_mem (f:=rename Atoms.old)
      (show Prepare.site ∈ Prepare.site :: raised Ω from List.mem_cons_self))
    shape small cap a

structure Frame (Γ : List (HF.Formula n)) (s C D : Fin n) : Prop where
  last : Pf Γ (atHeight s) 128
  carrier : Pf Γ (describes carrierF C s) 128
  edges : Pf Γ (describes edgeF D s) 128

private theorem split {p q : HF.Formula n} (t : Pf Γ (andF p q) d)
    (h : depth (andF p q) ≤ 760) : Pf Γ p (d+24) ∧
    Pf Γ q (d+24) ∧ depth q ≤ 760 := by
  have e : price (andF p q) ≤ K :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) 24).trans (by decide)
  exact ⟨t.left e,t.right e,by rw [depth_and] at h; omega⟩

private theorem unpackFrame {u v w z a : HF.Formula (n+1)}
    {Δ : List (HF.Formula (n+1))}
    (h : Pf Δ (andF u (andF v (andF w (andF z a)))) 0)
    (r : depth (ex (andF u (andF v (andF w (andF z a))))) ≤ 760) :
    Pf Δ u 128 ∧ Pf Δ w 128 ∧ Pf Δ z 128 := by
  rw [depth_ex] at r
  obtain ⟨a,t,q⟩ := split h ((Nat.le_add_right _ 3).trans r)
  obtain ⟨_,t,q⟩ := split t q
  obtain ⟨b,t,q⟩ := split t q
  obtain ⟨c,_⟩ := split t q
  exact ⟨a.enlarge le_rfl (by decide),b.enlarge le_rfl (by decide),c.enlarge le_rfl (by decide)⟩

theorem frame : Frame (opened Ω) 0 6 7 := by
  have h : Pf (opened Ω) stage 0 := get List.mem_cons_self
  have b := unpackFrame h small
  exact ⟨b.1,b.2.1,b.2.2⟩

variable {s C D : Fin n}

theorem Frame.map {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    (a : Frame Γ s C D) (h : Force.extend f Γ Δ) : Frame Δ (f s) (f C) (f D) := by
  have x := Force.carry h a.last
  have y := Force.carry h a.carrier
  have z := Force.carry h a.edges
  rw [atHeight,Line.rename_comp] at x
  rw [describes,Line.rename_comp,SetArithmetic.two_map] at y z
  exact ⟨x,y,z⟩

theorem added (p : HF.Formula (n+1)) (Γ : List (HF.Formula n)) :
    Force.extend Fin.succ Γ (p :: Γ.map (rename Fin.succ)) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

theorem Frame.openedAt (a : Frame Γ s C D) (p : HF.Formula (n+1)) :
    Frame (p :: Γ.map (rename Fin.succ)) s.succ C.succ D.succ :=
  a.map (added p Γ)

theorem Frame.push (a : Frame Γ s C D) (p : HF.Formula n) :
    Frame (p :: Γ) s C D :=
  ⟨a.last.weaken (fun _ h => .tail _ h),a.carrier.weaken (fun _ h => .tail _ h),
    a.edges.weaken (fun _ h => .tail _ h)⟩

end Q5Bounds.Frontend.SetProof.Order
end
