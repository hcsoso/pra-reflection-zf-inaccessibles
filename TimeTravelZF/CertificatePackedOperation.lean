import TimeTravelZF.CertificatePackedDirect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots substCons substNum substArgs substExpr replace substExtend)
open Parameter (Slot recursion)
open ClaimCode.Path.ArithmeticRead (direct)
variable {n m j d : Nat} (ρ : Fin n → Term d)
set_option maxHeartbeats 2000000


structure Op (m : Nat) where
  eval : ∀ {n : Nat}, Slot n → Term n → Term n → Slots n m → Term n
  subst : ∀ {n d : Nat} (ρ : Fin n → Term d) (S : Slot n) (p a : Term n) (σ : Slots n m),
    (eval S p a σ).subst ρ = eval (slot ρ S) (p.subst ρ) (a.subst ρ) (replace ρ σ)

namespace Op

def plain (A : Formula m) : Op m where
  eval _ _ _ σ := Pattern.form σ A
  subst ρ _ _ _ σ := Pattern.substForm ρ σ A

def marked (A : Formula m) : Op m where
  eval S _ _ σ := S.form σ A
  subst ρ S _ _ σ := subForm ρ S σ A

def both (P Q : Op m) : Op m where
  eval S p a σ := Assembly.conj (P.eval S p a σ) (Q.eval S p a σ)
  subst ρ S p a σ := by simp only [Assembly.conj,substCons,substNum,P.subst,Q.subst]

def imply (P Q : Op m) : Op m where
  eval S p a σ := arrow (P.eval S p a σ) (Q.eval S p a σ)
  subst ρ S p a σ := by simp only [arrow,substCons,substNum,P.subst,Q.subst]

def bindOne (P : Op (m+1)) : Op m where
  eval S p a σ := bind (P.eval S p a (Pattern.extend σ))
  subst ρ S p a σ := by simp only [bind,Term.subst_binary,substNum,P.subst,substExtend]

def records : Op 1 where
  eval _ p a σ := bind (arrow
    (Pattern.form (Pattern.extend σ) (TreeScan.Travel.mem (.var 1) (.var 0))) (arrow p a))
  subst ρ S p a σ := by
    simp only [bind,Term.subst_binary,arrow,substCons,substNum,Pattern.substForm,substExtend]

def select (P : Op j) (f : Fin j → Fin m) : Op m where
  eval S p a σ := P.eval S p a (fun d i => σ d (f i))
  subst ρ S p a _ := P.subst ρ S p a _

def consumer (P : Op (m+4)) : Op m :=
  (P.imply (plain .falsum)).bindOne.bindOne.bindOne.bindOne

def run (P : Op m) (S : Slot n) (p a : Term n) (v : Fin m → Term n) :=
  P.eval S p a (direct v)

theorem subRun (P : Op m) (S : Slot n) (p a : Term n) (v : Fin m → Term n) :
    (P.run S p a v).subst ρ = P.run (slot ρ S) (p.subst ρ) (a.subst ρ) (fun i => (v i).subst ρ) := by
  rw [run,run,P.subst,subDirect]

end Op
end TimeTravelZF.Arithmetic.Certificate.PathFold.Packed.Rename