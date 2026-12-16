import TimeTravelZF.BookBinders

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Library
open Script.Scan Lowering
variable {x g l r : Term n} {R : Formula n}
namespace Encode
open Source.Quote
variable {a b c d : Term n} {f h u v : Program 2}
abbrev env := Source.Quote.contextP
variable {A B : F} {s t : Tree} {Γ : Ctx}

def premise (e : Commutes Δ t Γ) :
    Builds Δ (addr (Replay.lower t Γ) Γ) (lowered (raw t Γ)) :=
  Proof.symmEq e

def split (left : Commutes Δ s (A.neg :: Γ)) (right : Commutes Δ t (B.neg :: Γ)) :
    Commutes Δ (.split A B s t) Γ := by
  have ea := ident (Δ := Δ) (form A)
  have eb := ident (Δ := Δ) (form B)
  have g := ident (Δ := Δ) (env Γ)
  have ga := cons ea g
  have both := cons eb ga
  have op := tag 4 (join ea eb)
  have stop := cell 2 op both (tip ea (cons (tag 8 ea) both)) (tip eb (cons (tag 8 eb) both))
  have side := one 1 (cons (tag 8 eb) g) (cons (tag 8 eb) ga) (premise right)
  exact transfer (cell 2 op g (ident (addr s (A.neg :: Γ))) (ident (addr t (B.neg :: Γ))))
    (lowerSplitEq _ _ _ _ _) (two ea g (two eb ga stop side) (premise left))

def double (e : Commutes Δ t (A :: Γ)) : Commutes Δ (.doubleNeg A t) Γ := by
  have ea := ident (Δ := Δ) (form A)
  have g := ident (Δ := Δ) (env Γ)
  exact transfer (one 5 ea g (ident (addr t (A :: Γ)))) (lowerNeg _ _ _)
    (two ea g (premise e) (tip (tag 8 ea) (cons (tag 8 ea) g)))

def objInst (A : F) (i : Nat) (e : Commutes Δ t ((A.inst i).neg :: Γ)) :
    Commutes Δ (.instanceAt A i t) Γ := by
  have ea := ident (Δ := Δ) (form (A.inst i))
  have key := ident (Δ := Δ) (mk (form A) (lit i))
  have g := ident (Δ := Δ) (env Γ)
  have ga := cons ea g
  exact transfer (one 7 key g (ident (addr t ((A.inst i).neg :: Γ))))
    (Inst.lowerInstance (denied t (A.inst i) Γ))
    (two ea g (one 7 key ga (tip ea (cons (tag 8 ea) ga))) (premise e))

def numInst (A : F) (i : Num) (e : Commutes Δ t ((A.instN i).neg :: Γ)) :
    Commutes Δ (.instanceN A i t) Γ := by
  have ea := ident (Δ := Δ) (form (A.instN i))
  have key := ident (Δ := Δ) (mk (form A) (num i))
  have g := ident (Δ := Δ) (env Γ)
  have ga := cons ea g
  exact transfer (one 9 key g (ident (addr t ((A.instN i).neg :: Γ))))
    (lowerNum (denied t (A.instN i) Γ))
    (two ea g (one 9 key ga (tip ea (cons (tag 8 ea) ga))) (premise e))
end Encode
end TreeScan.Library

end TimeTravelZF.Aux.Replay.Numeric.Internal
