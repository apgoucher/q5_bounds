import Q5Bounds.Q5.Lower.UniformVerifier
import Q5Bounds.Q5.Lower.MatrixEvalFinite

/-! # Truth of the single verifier at actual proof inputs

The finite evaluation table has its own search bound. Its size and
the code of its accepting run never enter the output of the clock. -/
namespace Q5Bounds.Q5.Lower.MatrixEval
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open NumericalEndpoint (translate)
open WholenessProof (lang)

def saved (ρ : Nat → Nat) (w y x : Nat) :=
  extend (extend (extend ρ 3 w) 2 y) 1 x

theorem check_iff (ρ : Nat → Nat) :
    (∃ L, check.limited L ρ) ↔ check.eval ρ := by
  change (∃ L, ∃ w, w < L ∧ w = ρ 1 ∧ ∃ y, y < L ∧ ∃ x, x < L ∧
    CodePair.join x y = w ∧ ∃ l, l < L ∧ ∃ d, d < L ∧ ∃ m, m < L ∧
      Table.body.limited L (Table.context (saved ρ w y x) l d m)) ↔
    ∃ w, w = ρ 1 ∧ ∃ y x, CodePair.join x y = w ∧ ∃ l d m,
      Table.body.eval (Table.context (saved ρ w y x) l d m)
  constructor
  · rintro ⟨L,w,_,hw,y,_,x,_,hx,l,hl,d,hd,m,_,ok⟩
    exact ⟨w,hw,y,x,hx,l,d,m,(Table.limited_iff _ _ _ _ _ hl hd).mp ok⟩
  · rintro ⟨w,hw,y,x,hx,l,d,m,ok⟩
    let L := w+y+x+l+d+m+1
    have hl : l < L := by unfold L; omega
    have hd : d < L := by unfold L; omega
    refine ⟨L,w,?_,hw,y,?_,x,?_,hx,l,hl,d,hd,m,?_,(Table.limited_iff _ _ _ _ _ hl hd).mpr ok⟩
    all_goals unfold L; omega

variable {T : Theory lang} {bad : P}

theorem verifier_spec (safe : Rejector T bad) {p : Matrix} (hp : RawEndpoint.Bounded p)
    (D : Request T p) (n : Nat) :
    GuardedInput.holds (translate (verifier bad)) n (ProofCode.input D) ↔ witnessed p n := by
  rw [run]
  constructor
  · rintro ⟨L,no | table⟩
    · exact (safe hp D n L no).elim
    · exact check_sound hp (ProofCode.tree D) rfl ((check_iff _).mp ⟨L,table⟩)
  · intro yes
    obtain ⟨L,table⟩ := (check_iff (data n (ProofCode.input D))).mpr
      (check_complete hp (ProofCode.tree D) rfl yes)
    exact ⟨L,.inr table⟩

theorem answers (safe : Rejector T bad) : Fixed.Answers T (verifier bad) :=
  fun hp D n => (verifier_spec safe hp D n).mp

end Q5Bounds.Q5.Lower.MatrixEval
