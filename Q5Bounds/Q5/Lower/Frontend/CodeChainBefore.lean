import Q5Bounds.Q5.Lower.Frontend.CodeVerifierSite
import Q5Bounds.Q5.Lower.Frontend.CodeForceAtoms

/-! # The two extra levels of membership in a name's child code -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Foundation.Chain
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K T Site valid edge ap pad get carry carryValid carryEdge comp)
open Line.Ground (beforeF progressiveF inductionF)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
variable {n m r d e h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p q x y z t : Fin n} {f : Fin n → Fin m}
    {σ : Fin r → Fin n} {u : HF.Formula (r+1)}

def box (u : HF.Formula (r+1)) := andF u (beforeF u)

def eval (u : HF.Formula (r+1)) (σ : Fin r → Fin n) (x : Fin n) :=
  rename (Fin.cases x σ) u

theorem mapEval (f : Fin n → Fin m) :
    rename f (eval u σ x) = eval u (f ∘ σ) (f x) := by
  rw [eval,eval,Line.rename_comp]
  congr 1
  exact funext (Fin.cases rfl fun _ => rfl)

theorem carryEval (i : Force.extend f Γ Δ) (a : Pf Γ (eval u σ x) d) :
    Pf Δ (eval u (f ∘ σ) (f x)) d := by
  rw [← mapEval]
  exact carry i a

theorem boxDepth (u : HF.Formula (r+1)) : depth (box u) ≤ depth u + 6 := by
  simp only [box,beforeF,depth_and,depth,depth_rename]
  omega

theorem evalDepth : depth (eval u σ x) = depth u := depth_rename _ _

theorem evalBefore (u : HF.Formula (r+1)) (σ : Fin r → Fin n) (x : Fin n) :
    eval (beforeF u) σ x = .all (.imp (.mem 0 x.succ) (eval u (Fin.succ ∘ σ) 0)) := by
  rw [eval,beforeF,rename,rename,rename,Line.rename_comp]
  exact congrArg (fun s => HF.Formula.all (.imp (.mem 0 x.succ) (rename s u)))
    (funext (Fin.cases rfl fun _ => rfl))

private theorem beforeRoom (a : depth u ≤ 2^251) (σ : Fin r → Fin n) (x : Fin n) :
    price (eval (beforeF u) σ x) ≤ K := by
  rw [price,evalDepth]
  simp only [beforeF,depth,depth_rename,K]
  omega

theorem atMember (a : depth u ≤ 2^251) (b : Pf Γ (eval (beforeF u) σ x) d)
    (m : Pf Γ (.mem y x) e) : Pf Γ (eval u σ y) (max d e+3) := by
  have k := beforeRoom a σ x
  rw [evalBefore] at b k
  have t := (b.allE y).enlarge (max_le le_rfl k) le_rfl
  rw [rename,mapEval,show atSlot y ∘ (Fin.succ ∘ σ) = σ from rfl] at t
  exact pad (ap t m) (by omega)

theorem allMembers (a : depth u ≤ 2^251)
    (b : Pf (.mem 0 x.succ :: Γ.map (rename Fin.succ)) (eval u (Fin.succ ∘ σ) 0) d) :
    Pf Γ (eval (beforeF u) σ x) (d+6) := by
  have k := beforeRoom a σ x
  rw [evalBefore] at k ⊢
  apply b.impI.allI.enlarge _ le_rfl
  simp only [price,depth] at k ⊢
  omega

theorem splitBox (a : depth u ≤ 2^251) (b : Pf Γ (eval (box u) σ x) d) :
    Pf Γ (eval u σ x) (d+24) ∧ Pf Γ (eval (beforeF u) σ x) (d+24) := by
  have k : price (eval (box u) σ x) ≤ K := by
    have j := boxDepth u
    rw [price,evalDepth]; unfold K; omega
  rw [eval,box,Line.rename_and] at b k
  exact ⟨b.left k, b.right k⟩

theorem joinBox (a : depth u ≤ 2^251) (b : Pf Γ (eval u σ x) d)
    (c : Pf Γ (eval (beforeF u) σ x) e) :
    Pf Γ (eval (box u) σ x) (max d e + 24) := by
  have k : price (eval (box u) σ x) ≤ K := by
    have j := boxDepth u
    rw [price,evalDepth]; unfold K; omega
  rw [eval,box,Line.rename_and] at k ⊢
  exact b.andI c k

theorem trim (a : depth u ≤ 2^251) (b : depth (box u) ≤ 2^251)
    (c : Pf Γ (eval (beforeF (box u)) σ x) d) : Pf Γ (eval (beforeF u) σ x) (d+33) := by
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=.mem 0 x.succ)
  exact allMembers a (pad (splitBox a (atMember b (carryEval i c)
    (get (d:=0) List.mem_cons_self))).1 (by omega))

theorem atThree (a : depth u ≤ 2^250)
    (c : Pf Γ (eval (beforeF (box (box u))) σ x) 0)
    (m : Pf Γ (.mem z y) 80) (l : Pf Γ (.mem y t) 80) (g : Pf Γ (.mem t x) 80) :
    Pf Γ (eval u σ z) 160 := by
  have u₁ := boxDepth u
  have u₂ := boxDepth (box u)
  have b := (splitBox (by omega) (atMember (by omega) c g)).2
  have v := (splitBox (by omega) (atMember (by omega) b l)).2
  exact pad (atMember (by omega) v m) (by decide)

end Q5Bounds.Frontend.SetProof.Foundation.Chain
end
