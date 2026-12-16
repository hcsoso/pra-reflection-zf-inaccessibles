import TimeTravelZF.LinkVaultWalk

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Correspondence
open Library.Encode Source.Quote Library.Partial.Walk
variable {Γ H : Ctx} {A B : F}
def schema : Formula 2 :=
  .eq (code (.unary .leftCode (.var 1)) (.unary .leftCode (.var 0)))
      (code (.unary .rightCode (.var 1)) (.unary .leftCode (.unary .rightCode (.var 0))))
def test := Test.code schema
def matchesAt (w v ctx h : Term n) := aligned test (pair w v) ctx h h
def agreement (w v f x : Term n) := Formula.eq (code w f) (code v x)

def readEq (w v f x t : Term n) :
    let σ : Fin 2 → Term n := Fin.cases (pair f (pair x t)) (Fin.cases (pair w v) Fin.elim0)
    Proof Δ (.eq (code (.unary .leftCode (σ 1)) (.unary .leftCode (σ 0))) (code w f)) :=
  mapTwo (run true) (pairFields.left _ _) (mapOne .rightCode (mapOne bindings (pairFields.left _ _)))

def rightEq (w v f x t : Term n) :
    Proof Δ (.eq (code (.unary .rightCode (pair w v)) (.unary .leftCode (.unary .rightCode (pair f (pair x t)))))
      (code v x)) :=
  mapTwo (run true) ((mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _))
    (mapOne .rightCode (mapOne bindings (pairFields.right _ _)))

theorem inst (w v f x t : Term n) :
    schema.subst (Fin.cases (pair f (pair x t)) (Fin.cases (pair w v) Fin.elim0)) =
    agreement (.unary .leftCode (pair w v)) (.unary .rightCode (pair w v))
      (.unary .leftCode (pair f (pair x t))) (.unary .leftCode (.unary .rightCode (pair f (pair x t)))) := by
  simp only [schema,agreement,Library.Partial.Walk.code,Env.nums,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst,Fin.cases_zero]
  rfl

def give (t : Term n) (e : Proof Δ (agreement w v f x)) :
    Proof Δ (row test (pair w v) f x t) := by
  apply (Test.correct (Fin.cases (pair f (pair x t)) (Fin.cases (pair w v) Fin.elim0))
    (show QuantifierFree schema from .eq _ _)).give
  rw [inst]
  exact (readEq w v f x t).eqTrans (e.eqTrans (rightEq _ _ _ _ _).symmEq)

def take (e : Proof Δ (row test (pair w v) f x t)) : Proof Δ (agreement w v f x) := by
  have p := (Test.correct (Fin.cases (pair f (pair x t)) (Fin.cases (pair w v) Fin.elim0))
    (show QuantifierFree schema from .eq _ _)).take e
  rw [inst] at p
  exact (readEq w v f x t).symmEq.eqTrans (p.eqTrans (rightEq _ _ _ _ _))

def select (ok : Proof Δ (matchesAt w v ctx h)) (hit : Proof Δ (Travel.mem ctx f)) :
    Proof Δ (agreement w v f (Inputs.pick ctx h f)) :=
  take (t := Inputs.pick ctx h f) (.conjRight (.conjRight (Inputs.select ok hit)))

def extend (ok : Proof Δ (matchesAt w v ctx h)) (e : Proof Δ (agreement w v f x)) :
    Proof Δ (matchesAt w v (push f ctx) (push x h)) :=
  Inputs.extend ok (give x e)
end Correspondence
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
