import Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotoneSetup

/-! # Using and abstracting a simultaneous comparison of two outputs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap rel relMap renRel)
open Unpair (before plusMap prodMap splitAt left right)
open Commutative (Facts)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v k : Fin n} {R : HF.Formula 3}

open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

theorem pointCarry (h : Force.extend f Γ Δ) (p : Pf Γ (point x i) d) :
    Pf Δ (point (f x) (f i)) d := by
  have t := carry h p
  rw [pointMap] at t
  exact t

theorem index (h : Pf Γ (point x i) 51) : Pf Γ (number i) 512 :=
  pad (h.left (show price (point x i) ≤ K by rw [price,pointDepth]; decide)) (by decide)

theorem applyAt (h : Pf Γ (point x i) d) (le : Pf Γ (before j i) e) (u v : Fin n) :
    Pf Γ (both x i j u v) (max (d+30) e + 1) := by
  have a := h.right (show price (point x i) ≤ K by rw [price,pointDepth]; decide)
  have b := (a.allE j).enlarge (max_le le_rfl (show price (rows x i) ≤ K by rw [price,rowsDepth]; decide)) le_rfl
  rw [outputsMap] at b
  have c : Pf Γ (outputs x i j) (d+26) := b
  have g := (c.allE u).enlarge (max_le le_rfl (show price (outputs x i j) ≤ K by rw [price,outputsDepth]; decide)) le_rfl
  rw [lastMap] at g
  have k : Pf Γ (last x i j u) (d+28) := g
  have l := (k.allE v).enlarge (max_le le_rfl (show price (last x i j u) ≤ K by rw [price,lastDepth]; decide)) le_rfl
  rw [checkMap] at l
  have q : Pf Γ (check x i j u v) (d+30) := l
  exact ap q le

theorem sumAt (t : Pf Γ (both x i j u v) d) (a : Pf Γ (plus x j u) 48)
    (b : Pf Γ (plus x i v) 48) : Pf Γ (before u v) (max (d+24) 48 + 2) := by
  have g := t.left (show price (both x i j u v) ≤ K by rw [price,bothDepth]; decide)
  exact pad (ap (ap g a) b) (by omega)

theorem productAt (t : Pf Γ (both x i j u v) d) (a : Pf Γ (prodF x j u) 48)
    (b : Pf Γ (prodF x i v) 48) : Pf Γ (before u v) (max (d+24) 48 + 2) := by
  have g := t.right (show price (both x i j u v) ≤ K by rw [price,bothDepth]; decide)
  exact pad (ap (ap g a) b) (by omega)

theorem pairRules (a : Pf (plus x i v :: plus x j u :: Γ) (before u v) d)
    (b : Pf (prodF x i v :: prodF x j u :: Γ) (before u v) d) :
    Pf Γ (both x i j u v) (d+28) := by
  have p : Pf Γ (rule symbols.add x i j u v) (d+4) :=
    a.impI.impI.enlarge (by simp only [price,depth,Unpair.plusDepth,show depth (before u v) = 2 from rfl]; decide) le_rfl
  have q : Pf Γ (rule symbols.mul x i j u v) (d+4) :=
    b.impI.impI.enlarge (by simp only [price,depth,Unpair.prodDepth,show depth (before u v) = 2 from rfl]; decide) le_rfl
  exact pad (p.andI q (show price (both x i j u v) ≤ K by rw [price,bothDepth]; decide)) (by omega)

theorem underTwo (Γ : List (HF.Formula n)) (p q : HF.Formula n) :
    Force.extend id Γ (q :: p :: Γ) :=
  Force.comp (Force.addContext Γ p) (Force.addContext _ q)

private theorem diagonal (F : Facts Γ) (x i u v : Fin n) :
    Pf Γ (both x i i u v) 23028 := by
  apply pairRules (d:=23000)
  · have h := F.map (underTwo Γ (plus x i u) (plus x i v))
    have e := Unpair.LeftProof.sameAdd (x:=x) (y:=i) (u:=u) (v:=v)
      h.data h.compare (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact pad (right (p:=.mem u v) e (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)
  · have h := F.map (underTwo Γ (prodF x i u) (prodF x i v))
    have e := Unpair.LeftProof.sameMul (x:=x) (y:=i) (u:=u) (v:=v)
      h.data h.compare (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact pad (right (p:=.mem u v) e (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem equal (F : Facts Γ) (x u v : Fin n) (h : Pf Γ (.eq j i) 48) :
    Pf Γ (both x i j u v) 24000 := by
  have E := F.data.basis.env
  have a : AddAdvance.Agree Γ (atSlot i) (atSlot j) 512 := by
    refine Fin.cases ?_ ?_
    · exact ⟨pad (E.symm h) (by decide),pad h (by decide)⟩
    intro z
    exact ⟨pad (E.refl z) (by decide),pad (E.refl z) (by decide)⟩
  have k := AddAdvance.congrFull E (both x.succ i.succ 0 u.succ v.succ)
    (by rw [bothDepth]; decide) _ _ a (by decide)
  rw [bothMap,bothMap,bothDepth] at k
  exact pad (ap k (diagonal F x i u v)) (by decide)

def branch (Γ : List (HF.Formula n)) (i : Fin n) :=
  before 2 i.succ.succ.succ ::
    ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)

theorem into (Γ : List (HF.Formula n)) (i : Fin n) :
    Force.extend (Fin.succ ∘ Fin.succ ∘ Fin.succ) Γ (branch Γ i) := by
  intro p h
  rw [← Line.rename_comp,← Line.rename_comp]
  exact .tail _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem h)))

theorem allRows (a : Pf (branch Γ i) (both x.succ.succ.succ i.succ.succ.succ 2 1 0) d) :
    Pf Γ (rows x i) (d+14) := by
  unfold branch at a
  apply a.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,bothDepth,show depth (before (2 : Fin (n+3)) i.succ.succ.succ) = 2 from rfl]
  decide

theorem start (F : Facts Γ) (x : Fin n) (a : Pf Γ (empty i) 24) :
    Pf Γ (point x i) 24038 := by
  have t := into Γ i
  have b : Pf (branch Γ i) (before 2 i.succ.succ.succ) 0 := get List.mem_cons_self
  have h : Pf (branch Γ i) (empty i.succ.succ.succ) 24 := carry t a
  have c := (h.allE 2).enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have eq := pad (ap b c) (by decide : max 0 (24+2) + 1 ≤ 48)
  have o : Pf Γ (rows x i) (24000+14) :=
    allRows (equal (F.map t) x.succ.succ.succ 1 0 eq)
  have ni := Commutative.emptyNumber F.data.basis.env a
  exact ni.andI o (show price (point x i) ≤ K by rw [price,pointDepth]; decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
end
