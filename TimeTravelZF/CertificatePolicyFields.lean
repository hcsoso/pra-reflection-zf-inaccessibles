import TimeTravelZF.CertificatePolicyTransport

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template.Standard (Admissible Populated)
variable {n m j : Nat} {Γ : List (Formula m)} {A B : Formula m}
variable {slot : Slot 2} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}


namespace Procedure


open TreeScan.Travel
variable {x y z : Term m}

def fields (x y z : Term m) :=
  Formula.imp (.eq x (pair y z)) (.conj (.eq (fst x) y) (.eq (snd x) z))

def fieldSchema : Formula 3 := fields (.var 0) (.var 1) (.var 2)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate in
def fieldProof : Proof [] fieldSchema :=
  .impIntro (.conjIntro (leftField (.logical (.premise .zero)))
    (rightField (.logical (.premise .zero))))

def unpack (lt : Slot.formulaPeak fieldSchema < slot.arity)
    (e : Procedure slot Γ (.eq x (pair y z))) :
    Procedure slot Γ (.conj (.eq (fst x) y) (.eq (snd x) z)) := by
  let f : Fin 3 → Term m := Fin.cases x (Fin.cases y (Fin.cases z Fin.elim0))
  have h : Procedure slot Γ (fieldSchema.subst f) := .fixed f fieldProof lt
  simp only [fieldSchema,fields,Formula.subst,pair,fst,snd,Term.subst_binary,Term.subst_unary,
    Term.subst] at h
  exact .impElim h e

def first (lt : Slot.formulaPeak fieldSchema < slot.arity)
    (e : Procedure slot Γ (.eq x (pair y z))) : Procedure slot Γ (.eq (fst x) y) :=
  (unpack lt e).conjLeft

def second (lt : Slot.formulaPeak fieldSchema < slot.arity)
    (e : Procedure slot Γ (.eq x (pair y z))) : Procedure slot Γ (.eq (snd x) z) :=
  (unpack lt e).conjRight

end Procedure
end TimeTravelZF.Arithmetic.Certificate.Parameter
