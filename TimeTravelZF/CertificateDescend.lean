import TimeTravelZF.CertificateTraversalBound

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Descend
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open ArithTransfer Rows
open Source.Quote (addr)
open Traversal (Rules)
open Aux.Union (tail)
variable {n m k : Nat} {Γ : Ctx} {A B : Signed.Formula} {f : Rules}

def side (d : Bool) (k : Nat) (A : Signed.Formula) :=
  if d then numeric Signed.Term.var A else object k A
def state (d : Bool) (k : Nat) (A : Signed.Formula) (Γ : Ctx) :=
  node A.code (node d.toNat (node k (AddressCode.ctxCode Γ)))
def Computes (f : Rules) (d : Bool) (k : Nat) (A : Signed.Formula) (Γ : Ctx) (t : Tree) :=
  f.Complete A.code (state d k A Γ) (program (addr t Γ))

structure Both (f : Rules) (A : Signed.Formula) : Prop where
  read : ∀ {n m k : Nat} {Γ : Ctx} (h : Inputs n m k 0 Signed.Term.var Γ)
    (ht : A.arity ≤ k) (hk : k < n) (l : leastInductive k ∈ Γ)
    (a : object k A ∈ Γ) (b : (numeric Signed.Term.var A).neg ∈ Γ),
    Computes f false k A Γ ((formulas A).read h ht hk l a b).erase
  give : ∀ {n m k : Nat} {Γ : Ctx} (h : Inputs n m k 0 Signed.Term.var Γ)
    (ht : A.arity ≤ k) (hk : k < n) (l : leastInductive k ∈ Γ)
    (a : numeric Signed.Term.var A ∈ Γ) (b : (object k A).neg ∈ Γ),
    Computes f true k A Γ ((formulas A).give h ht hk l a b).erase

def NegRule (f : Rules) :=
  ∀ (d : Bool) (k : Nat) (A : Signed.Formula) (Γ : Ctx) (u : Tree),
    Computes f (!d) k A (side (!d) k A :: Γ) u →
    Computes f d k (.neg A) Γ (.doubleNeg (side (!d) k A) u)

def opened (d : Bool) (k : Nat) (A B : Signed.Formula) (Γ : Ctx) :=
  side d k A :: side d k B :: Γ

def ConjRule (f : Rules) :=
  ∀ (d : Bool) (k : Nat) (A B : Signed.Formula) (Γ : Ctx) (u v : Tree),
    Computes f d k A ((side (!d) k A).neg :: opened d k A B Γ) u →
    Computes f d k B ((side (!d) k B).neg :: opened d k A B Γ) v →
    Computes f d k (.conj A B) Γ (.unpack (side d k A) (side d k B)
      (.split (side (!d) k A) (side (!d) k B) u v))

theorem negative (rule : NegRule f) (p : Both f A) : Both f (.neg A) := by
  constructor
  · intro n m k Γ h ht hk l a b
    exact rule false k A Γ _ (p.give (h.cons _) ht hk (List.mem_cons_of_mem _ l)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ a))
  · intro n m k Γ h ht hk l a b
    exact rule true k A Γ _ (p.read (h.cons _) ht hk (List.mem_cons_of_mem _ l)
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ a))

theorem conjunction (rule : ConjRule f) (p : Both f A) (q : Both f B) :
    Both f (.conj A B) := by
  constructor
  · intro n m k Γ h ht hk l a b
    simp only [Signed.Formula.arity, Nat.max_le] at ht
    exact rule false k A B Γ _ _
      (p.read (((h.cons _).cons _).cons _) ht.1 hk (List.mem_cons_of_mem _ (tail l))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
      (q.read (((h.cons _).cons _).cons _) ht.2 hk (List.mem_cons_of_mem _ (tail l))
        (tail (List.mem_cons_self ..)) (List.mem_cons_self ..))
  · intro n m k Γ h ht hk l a b
    simp only [Signed.Formula.arity, Nat.max_le] at ht
    exact rule true k A B Γ _ _
      (p.give (((h.cons _).cons _).cons _) ht.1 hk (List.mem_cons_of_mem _ (tail l))
        (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
      (q.give (((h.cons _).cons _).cons _) ht.2 hk (List.mem_cons_of_mem _ (tail l))
        (tail (List.mem_cons_self ..)) (List.mem_cons_self ..))

end TimeTravelZF.Arithmetic.Certificate.Descend