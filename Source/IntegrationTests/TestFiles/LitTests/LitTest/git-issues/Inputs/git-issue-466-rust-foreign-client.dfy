module Client {
 import Refined
 import Again
 import Qualified
 import QualifiedPeer
 import Base
 import Peer
 import Third
 method Main() {
  var x:=new Refined.Storage<int>.Init(11);
  var y:=new Again.Storage<int>.Init(17);
  x.Bump(5); y.Bump(7);
  assert x.value==16 && y.value==24;
  var p:Refined.Protocol<int>:=x;
  var q:Again.Protocol<int>:=y;
  print x.Read(), " ", y.Read(), " ", p.Foreign(31), " ", q.Generated(37), "\n";
  print Base.Value(5), " ", Base.Start, " ", Base.Node(Peer.Wrap(Third.More(Base.Leaf(23)))).branch.twig.tree.value, "\n";
  var d:Base.Tiny := 5;
  var a := new int[0];
  print d, " ", a.Length, "\n";
  var a1,b1 := p.Pair(41);
  print a1, " ", b1, "\n";
  var z:=new Qualified.QualifiedStorage();
  var w:=new QualifiedPeer.Other();
  var u:=new QualifiedPeer.Opaque();
  print z.Local(), " ", w.Local(), " ", u.Read(), " ", x.added, " ", y.added, "\n";
 }
}
