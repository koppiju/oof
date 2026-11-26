# Values and ownership

Every value in oof has exactly one owner at any time: the variable, field, array element or heap allocation it is
stored in. When the owner goes away, the value is destroyed. This chapter describes how values are transferred
between owners and when they are destroyed. How links to values are kept safe is the subject of the
[next chapter](../hbc/index.md).
