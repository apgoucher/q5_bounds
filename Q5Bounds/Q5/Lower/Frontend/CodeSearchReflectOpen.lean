import Q5Bounds.Q5.Lower.Frontend.CodeSearchReflectBase

/-! # The four witnesses hidden in a checked matrix -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open Force
open SetArithmetic (rename two three)
open private Line.rename_and Line.rename_ex Line.rename_comp Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.depth_bound from Q5Bounds.Q5.Lower.Frontend.CodeLineGround
variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {σ τ : Fin r → Fin n}
    {x y p q t z : Fin n} {a b : HF.Formula r} {u : HF.Formula (r+1)}
    {P Q : HF.Formula n}
attribute [local irreducible] Force.tr

open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open private Search.checkedBound from Q5Bounds.Q5.Lower.Frontend.CodeSetSearchDepth

variable {U : HF.Formula 3} {A : HF.Formula (n+1)}

private structure Cell (Γ : List (HF.Formula n)) (P : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ P d
  size : depth P ≤ 2^253

private theorem cap (h : depth P ≤ 2^253) : price P+64 ≤ K := by
  unfold price K
  omega

private theorem Cell.left (a : Cell Γ (andF P Q) d) : Cell Γ P (d+24) := by
  have r := a.size
  refine ⟨a.pf.left ((Nat.le_add_right _ 64).trans (cap r)),?_⟩
  rw [depth_and] at r
  omega

private theorem Cell.right (a : Cell Γ (andF P Q) d) : Cell Γ Q (d+24) := by
  have r := a.size
  refine ⟨a.pf.right ((Nat.le_add_right _ 64).trans (cap r)),?_⟩
  rw [depth_and] at r
  omega

private theorem Cell.opened (a : Cell Γ (ex A) d) :
    Cell (A :: Γ.map (rename Fin.succ)) A 0 := by
  have r := a.size
  rw [depth_ex] at r
  exact ⟨get List.mem_cons_self,by omega⟩

private theorem Cell.leave (a : Cell Γ (ex A) 0)
    (b : Pf (A :: Γ.map (rename Fin.succ)) (rename Fin.succ P) d)
    (h : depth P ≤ 2^253) : Pf Γ P (d+48) :=
  pad (a.pf.exE b (cap a.size) (cap h)) (by omega)

def fixed : Site 10 := ⟨6,7,8⟩

def block (U : HF.Formula 3) : HF.Formula 10 :=
  andF (Force.valid fixed 0) <|
    andF (checkAt 1 4) <| andF (checkAt 2 5) <| andF (checkAt 3 9) <|
    andF (named fixed 1) <| andF (named fixed 2) <| andF (named fixed 3)
      (tr fixed 0 (three 1 2 3) U)

theorem checkedEq (U : HF.Formula 3) : checked U = ex (ex (ex (ex (block U)))) := by
  rw [checked,Restricted.test,Line.Ground.renameTranslate]
  let f : Fin 7 → Fin 10 :=
    Fin.cases 0 (Fin.cases 6 (Fin.cases 7 (Fin.cases 8 (three 1 2 3))))
  have e : f ∘ Restricted.slots = three 1 2 3 := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun b => b.elim0))) i
  rw [show (Fin.cases 0 (Fin.cases 6 (Fin.cases 7 (Fin.cases 8 (three 1 2 3))))) = f
    from rfl,e]
  unfold block tr
  rfl

private theorem underBlock {Δ : List (HF.Formula 10)}
    (s : Agrees Δ fixed U) (small : depth U ≤ 2^244)
    (m : Pf Δ (number 4) T) (n : Pf Δ (number 5) T) (z : Pf Δ (number 9) T)
    (h : Cell Δ (block U) 0) :
    Pf Δ (rename (three 4 5 9) U) (cost U+1) := by
  have checks := h.right
  have names := checks.right.right.right
  have a : Args Δ fixed (three 4 5 9) (three 1 2 3) := by
    constructor
    · intro i
      exact Fin.cases m (Fin.cases n (Fin.cases z (fun i => i.elim0))) i
    · intro i
      exact Fin.cases (pad names.left.pf (by decide)) (Fin.cases
        (pad names.right.left.pf (by decide)) (Fin.cases
          (pad names.right.right.left.pf (by decide)) (fun i => i.elim0))) i
    · intro i
      exact Fin.cases (pad checks.left.pf (by decide)) (Fin.cases
        (pad checks.right.left.pf (by decide)) (Fin.cases
          (pad checks.right.right.left.pf (by decide)) (fun i => i.elim0))) i
  have result := (s.use small (p:=0) (pad h.left.pf (by decide)) a).down
  exact pad (ap result names.right.right.right.pf) (by unfold cost; omega)

def groundSite : Site 6 := ⟨2,3,4⟩

theorem applyPoint {Γ : List (HF.Formula 6)}
    (s : Agrees Γ groundSite U) (small : depth U ≤ 2^244)
    (m : Pf Γ (number 0) T) (n : Pf Γ (number 1) T) (z : Pf Γ (number 5) T)
    (h : Pf Γ (checked U) 0) :
    Pf Γ (rename (three 0 1 5) U) (cost U+193) := by
  have b : depth (checked U) ≤ 2^253 :=
    (Search.checkedBound (small.trans (by decide : 2^244 ≤ 2^250))).trans (by decide)
  rw [checkedEq] at b h
  have a := Cell.mk h b
  let A := block U
  have f := Force.comp (Force.comp (Force.comp (Order.added (ex (ex (ex A))) Γ)
    (Order.added (ex (ex A)) _)) (Order.added (ex A) _)) (Order.added A _)
  have s₁ := carry f m
  have s₂ := carry f n
  have s₃ := carry f z
  rw [Line.rename_number] at s₁ s₂ s₃
  have r := underBlock (s.map f) small s₁ s₂ s₃ a.opened.opened.opened.opened
  let P := rename (three (0 : Fin 6) 1 5) U
  let L := rename Fin.succ P
  let M := rename Fin.succ L
  let R := rename Fin.succ M
  have c : depth P ≤ 2^253 := by rw [show P = rename (three 0 1 5) U from rfl,depth_rename]; omega
  have d : depth L ≤ 2^253 := (depth_rename _ _).le.trans c
  have e : depth M ≤ 2^253 := (depth_rename _ _).le.trans d
  have g : depth R ≤ 2^253 := (depth_rename _ _).le.trans e
  have eq : rename Fin.succ R = rename (three 4 5 9) U := by
    simp only [R,M,L,P,Line.rename_comp,SetArithmetic.three_map]
    rfl
  rw [← eq] at r
  exact a.leave (a.opened.leave (a.opened.opened.leave
    (a.opened.opened.opened.leave r g) e) d) c

variable {Ω : List (HF.Formula 1)}
open CodeInduction.ForcedFinish

def siteSlots (i : Fin 12) : Fin 6 :=
  if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 4 else 5

def atOrder (Ω : List (HF.Formula 1)) :=
  rename (three (0 : Fin 4) 1 2) Link.orderF ::
    ((Ω.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)

def atFirst (Ω : List (HF.Formula 1)) :=
  number 0 :: (number 3 :: atOrder Ω).map (rename Fin.succ)

def atPoint (Ω : List (HF.Formula 1)) (U : HF.Formula 3) :=
  checked U :: number 0 :: (atFirst Ω).map (rename Fin.succ)

private theorem raisedAt (u : HF.Formula 1) (i : u ∈ Ω) :
    rename (fun _ => Fin.last 3) u ∈ atOrder Ω := by
  have a := List.mem_map_of_mem (f:=rename Fin.succ) i
  have b := List.mem_map_of_mem (f:=rename Fin.succ) a
  have c := List.mem_map_of_mem (f:=rename Fin.succ) b
  rw [Line.rename_comp,Line.rename_comp] at c
  have e : (Fin.succ ∘ Fin.succ) ∘ (Fin.succ : Fin 1 → Fin 2) =
      fun _ => Fin.last 3 := funext (Fin.cases rfl fun i => i.elim0)
  rw [e] at c
  exact .tail _ c

theorem intoPoint (Ω : List (HF.Formula 1)) (U : HF.Formula 3) :
    Force.extend siteSlots (atSite Ω) (atPoint Ω U) := by
  intro u i
  have f : Force.extend Fin.succ (atOrder Ω) (atFirst Ω) :=
    fun p j => .tail _ (List.mem_map_of_mem (.tail _ j))
  have g : Force.extend Fin.succ (atFirst Ω) (atPoint Ω U) :=
    fun p j => .tail _ (.tail _ (List.mem_map_of_mem j))
  rcases List.mem_cons.mp i with rfl | r
  · have a := (Force.comp f g) _ (show rename (three 0 1 2) Link.orderF ∈ atOrder Ω
      from List.mem_cons_self)
    rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
    rw [Line.rename_comp,SetArithmetic.three_map] at a
    exact a
  · obtain ⟨u,j,rfl⟩ := List.mem_map.mp r
    have a := (Force.comp f g) _ (raisedAt u j)
    rw [Line.rename_comp] at a ⊢
    exact a

theorem verdict (s : Agrees (atSite Ω) progressSite U) (small : depth U ≤ 2^244) :
    Pf (atPoint Ω U) (rename (three 0 1 5) U) (cost U+193) := by
  have f : Force.extend Fin.succ (atFirst Ω) (atPoint Ω U) :=
    fun p j => .tail _ (.tail _ (List.mem_map_of_mem j))
  have n := carry f (get (u:=number 0) (d:=T) List.mem_cons_self)
  have z : Pf (atFirst Ω) (rename Fin.succ (number 3)) T :=
    get (.tail _ (List.mem_map_of_mem List.mem_cons_self))
  rw [Line.rename_number] at n z
  have t := carry f z
  rw [Line.rename_number] at t
  exact applyPoint (s.map (intoPoint Ω U)) small
    (get (.tail _ List.mem_cons_self)) n t (get List.mem_cons_self)

private theorem bindAll {A B : HF.Formula 4} {C : HF.Formula 5}
    {D E G : HF.Formula 6}
    (z : depth (A.imp (B.imp (.all (C.imp (.all (D.imp (E.imp G))))))) ≤ 2^253)
    (h : Pf (E :: D :: (C :: (B :: A ::
      ((Ω.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)).map
        (rename Fin.succ)).map (rename Fin.succ)) G d) :
    Pf Ω (.all (.all (.all (A.imp (B.imp (.all (C.imp (.all (D.imp (E.imp G)))))))))) (d+30) := by
  apply h.impI.impI.allI.impI.allI.impI.impI.allI.allI.allI.enlarge _ le_rfl
  simp only [price,depth,K] at z ⊢
  omega

theorem reflect (s : Agrees (atSite Ω) progressSite U) (small : depth U ≤ 2^244) :
    Pf Ω (.all (.all (.all (reflectBody U)))) (cost U+223) := by
  have h := verdict s small
  have z := reflectDepth (small.trans (by decide : 2^244 ≤ 2^250))
  unfold reflectBody pointwise at z
  exact bindAll z h

end Q5Bounds.Frontend.SetProof.Search.Reflection
end
